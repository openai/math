module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.ChartCaps

/-!
# Certifying a symbolic cap

Given a Bridge evaluate symbolic x:X→P at a Cap line over the ring R.
To use this evaluation one may have to extend the bridge:
free variables, localization. `Cert` asserts one can do this after
any other extension; thus certifications compose.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

namespace Bridge

variable {W Z U : Type} [AddCommMonoid W] [AddCommMonoid Z] [AddCommMonoid U]
  {X Y T R : Type} [CommRing R] [Algebra K0 R]
  {G : Bridge W X R} {H : Bridge Z Y R} {K : Bridge U T R}

structure Step (G : Bridge W X R) (H : Bridge Z Y R) where
  grade : W →+ Z
  back : Y → X
  lift {w f a} : G w f a → H (grade w) (f ∘ back) a

def Step.id (G : Bridge W X R) : Step G G := ⟨.id _,_root_.id,fun h => h⟩

def Step.trans (e : Step G H) (d : Step H K) : Step G K :=
  ⟨d.grade.comp e.grade,e.back ∘ d.back,fun h => d.lift (e.lift h)⟩

def left (G : Bridge W X R) (H : Bridge Z Y R) : Step G (G.pair H) :=
  ⟨(AddMonoidHom.id W).prod 0,Prod.fst, G.fst H⟩

def right (G : Bridge W X R) (H : Bridge Z Y R) : Step H (G.pair H) :=
  ⟨(0 : Z →+ W).prod (.id _),Prod.snd,G.snd H⟩

section Localize

variable {w : W} {d : X → K0}

def Fraction (_h : G w d 1) (u : W) (f : {t // d t ≠ 0} → K0) (a : R) : Prop :=
  ∃ (n : ℕ) (g : X → K0), G (u+n • w) g a ∧ ∀ t, g t.val = f t * d t.val ^ n

lemma frac (h : G w d 1) {u f a} (ha : G u f a) :
    Fraction h u (f ∘ Subtype.val) a :=
  ⟨0,f,by simpa,fun _ => by simp⟩

lemma pow_one (h : G w d 1) (n : ℕ) : G (n • w) (d^n) 1 := by
  induction n with
  | zero => simp; exact G.one
  | succ n ih => rw [succ_nsmul,pow_succ]; simpa using G.mul ih h

def divide (h : G w d 1) : Bridge W {t // d t ≠ 0} R where
  atGrade := Fraction h
  zero u := frac h (G.zero u)
  const c := frac h (G.const c)
  add := by
    rintro u f g a b ⟨n,F,ha,hf⟩ ⟨m,F',hb,hg⟩
    refine ⟨n+m,F*d^m+F'*d^n,G.add ?_ ?_, fun t => ?_⟩
    · rw [add_smul,← add_assoc]
      simpa using G.mul ha (pow_one h m)
    · rw [add_comm n,add_smul,← add_assoc]
      simpa using G.mul hb (pow_one h n)
    · simp [hf,hg,pow_add]
      ring
  mul := by
    rintro u v f g a b ⟨n,F,ha,hf⟩ ⟨m,F',hb,hg⟩
    exact ⟨n+m,F*F', by rw [add_smul,add_add_add_comm]; exact G.mul ha hb,
      fun t => by simp [hf,hg,pow_add]; ring⟩
  detects := by
    rintro u a ⟨n,F,ha,hf⟩
    have e : F*d = 0 := by
      funext x
      by_cases hd : d x = 0
      · simp [hd]
      have : F x = 0 := by simpa using hf ⟨x,hd⟩
      simp [this]
    have := G.mul ha h
    rw [e,mul_one] at this
    exact G.detects this

def localize (h : G w d 1) : Step G (divide h) :=
  ⟨.id _, Subtype.val,frac h⟩

lemma div_zero_grade (h : G w d 1) {f a} (ha : G w f a) :
    divide h 0 (fun t => f t.val / d t.val) a :=
  ⟨1,f,by simpa,fun t => by rw [_root_.pow_one,div_mul_cancel₀ _ t.property]⟩

end Localize

variable [Quartic] {x y : X → P} {Q Q' : Mat R}

lemma Reads.step (h : G.Reads x Q) (e : Step G H) :
    H.Reads (x ∘ e.back) Q := by
  obtain ⟨q,hq,hx⟩ := h
  exact ⟨q ∘ e.back,fun i j => by simpa using! e.lift (hq i j),fun _ => hx _⟩

def CertQ (G : Bridge W X R) (x : X → P) (Q : Mat R) : Prop :=
  ∀ {Z : Type} [AddCommMonoid Z] {Y : Type} {H : Bridge Z Y R} (e : Step G H),
    ∃ (U : Type) (_ : AddCommMonoid U) (T : Type) (K : Bridge U T R) (d : Step H K),
      K.Reads (x ∘ e.back ∘ d.back) Q

lemma Reads.certQ (h : G.Reads x Q) : CertQ G x Q :=
  fun e => ⟨_,_,_,_,Step.id _,h.step e⟩

lemma CertQ.valid (h : CertQ G x Q) : Valid Q := by
  obtain ⟨_,_,_,_,_,r⟩ := h (Step.id G)
  exact r.valid

open Matrix

lemma certQ_coord (G : Bridge W X R) (x : X → P) {w : W}
    {v : X → Vec → K0} (hv : ∀ t, ∃ c : K0, v t = c • coords (x t))
    {a : Vec → R} (ha : ∀ i, G w (fun t => v t i) (a i)) (hq : Projects Q a) :
    CertQ G x Q := by
  obtain ⟨r,hr,rfl⟩ := hq
  intro Z _ Y H e
  let K := H.pair (free r)
  let v' (p : Y × (Vec → K0)) := v (e.back p.1)
  let d p := v' p ⬝ᵥ p.2
  have hm i j : K (e.grade w,0) (fun p => v' p i * p.2 j) (a i * r j) :=
    Pair.tensor (w := (e.grade w,0)) (e.lift (ha i)) (free_var r j)
  have hd : K (e.grade w,0) d 1 := hr ▸ K.sum (fun i _ => hm i i)
  refine ⟨_,_,_,_, (H.left _).trans (localize hd),
    fun t => of (fun i j => v' t.val i * t.val.2 j / d t.val),
    fun i j => div_zero_grade hd (hm i j), fun t => ?_⟩
  have h : Projects (of (fun i j => v' t.val i * t.val.2 j / d t.val)) (v' t.val) := by
    refine ⟨(d t.val)⁻¹ • t.val.2,?_,?_⟩
    · rw [dotProduct_smul]
      exact inv_mul_cancel₀ t.property
    · ext i j
      simp [vecMulVec,div_eq_mul_inv]; ring
  obtain ⟨c,hc⟩ : ∃ c : K0, v' t.val = c • coords (x (e.back t.val.1)) := hv _
  exact Projects.of_smul (c := c) (w := coords (x (e.back t.val.1))) (by rw [← hc]; exact h)

variable [Package] {l m : Line R}

/-- Evaluation of a symbolic point in the bridge. -/
def Cert (G : Bridge W X R) (x : X → P) (l : Line R) : Prop :=
  ∃ Q, Caps Q l ∧ CertQ G x Q

lemma CertQ.line (h : CertQ G x Q) : ∃ l, Caps Q l ∧ G.Cert x l := by
  obtain ⟨l,c⟩ := (valid_iff Q).mp h.valid
  exact ⟨l,c,Q,c,h⟩

lemma Cert.certQ (h : G.Cert x l) (c : Caps Q l) : CertQ G x Q := by
  obtain ⟨Q',c',cq⟩ := h
  intro _ _ _ _ e
  obtain ⟨_,_,_,K,d,r⟩ := cq e
  exact ⟨_,_,_,_, d.trans (K.left _), (r.fst _).also ((caps_iff c' _).mp c) (K.scans_free Q)⟩

lemma Cert.step (h : G.Cert x l) (e : Step G H) : H.Cert (x ∘ e.back) l := by
  obtain ⟨Q,c,cq⟩ := h
  exact ⟨Q,c,fun d => cq (e.trans d)⟩

lemma Cert.eq (h : G.Cert x l) (h' : G.Cert y m) (e : ∀ t, red (x t) = red (y t)) : l = m := by
  obtain ⟨Q,c,cq⟩ := h
  obtain ⟨Q',c',cq'⟩ := h'
  obtain ⟨_,_,_,_,d,r⟩ := cq (Step.id _)
  obtain ⟨_,_,_,_,d',r'⟩ := cq' d
  exact ((caps_iff c _).mpr ((r.step d').same r' (fun _ => e _))).unique c'

lemma Reads.plus (h : G.Reads x Q) (h' : G.Reads y Q') :
    G.Reads (fun t => x t + y t) (plus Q Q') := by
  obtain ⟨q,hq,hx⟩ := h
  obtain ⟨q',hq',hy⟩ := h'
  refine ⟨fun t => Cap.plus (q t) (q' t), Scans.op ?_ _, fun t => ?_⟩
  · rintro (_|_)
    · exact hq
    · exact hq'
  · rw [← tor_iff_ref, map_add,map_add]
    exact ((tor_iff_ref ..).mpr (hx t)).plus ((tor_iff_ref ..).mpr (hy t))

lemma Reads.neg (h : G.Reads x Q) :
    G.Reads (fun t => -x t) (times (-1) Q) := by
  obtain ⟨q,hq,hx⟩ := h
  refine ⟨fun t => times (-1) (q t), Scans.op (fun _ => hq) _, fun t => ?_⟩
  rw [← tor_iff_ref,map_neg,map_neg]
  simpa using ((tor_iff_ref ..).mpr (hx t)).times (-1)

lemma Cert.add (h : G.Cert x l) (h' : G.Cert y m) :
    G.Cert (fun t => x t + y t) (l+m) := by
  obtain ⟨Q,c,cq⟩ := h
  obtain ⟨Q',c',cq'⟩ := h'
  refine ⟨_,c.plus c',?_⟩
  intro _ _ _ _ e
  obtain ⟨_,_,_,_,d,r⟩ := cq e
  obtain ⟨_,_,_,_,d',r'⟩ := cq' (e.trans d)
  exact ⟨_,_,_,_,d.trans d',(r.step d').plus r'⟩

lemma Cert.neg (h : G.Cert x l) : G.Cert (fun t => -x t) (-l) := by
  obtain ⟨Q,c,cq⟩ := h
  refine ⟨times (-1) Q, by simpa using c.times (-1),?_⟩
  intro _ _ _ _ e
  obtain ⟨_,_,_,_,d,r⟩ := cq e
  exact ⟨_,_,_,_,d,r.neg⟩

lemma cert_tor (G : Bridge W X R) (p : P) : G.Cert (fun _ => p) (tor R (red p)) := by
  obtain ⟨Q,h⟩ := exists_ref p
  exact ⟨_,h.caps R,(G.reads_ref h).certQ⟩

lemma Cert.column (h : G.Cert x l) (c : Caps Q l)
    {w} {v : X → Vec → K0} (hv : ∀ t, ∃ a : K0, v t = a • coords (x t))
    {a : Vec → R} (ha : ∀ i, G w (fun t => v t i) (a i)) (i j k) :
    Q i k * a j = Q j k * a i := by
  obtain ⟨_,_,_,K,d,q,hq,hx⟩ := h.certQ c (Step.id _)
  refine K.eq (K.mul (hq i k) (d.lift (ha j))) (K.mul (hq j k) (d.lift (ha i))) (fun t => ?_)
  obtain ⟨s,e⟩ := hv (d.back t)
  have cr : coords (x (d.back t)) j * q t i k = _ := (hx t).projects.cross j i k
  simp only [Pi.mul_apply,Function.comp_apply,e,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm,mul_assoc,cr,mul_comm (q t j k),mul_assoc]
  rfl

end Bridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
