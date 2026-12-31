module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Spectrum

/-!
# Glyphs

Syntax for signals at biased readings: face, orientation,
integral twist, pin pattern. All kicks except pure tones, and all
outgoing tests, will be glyphs. We have formulas for the word
and arch coefficients separately (in particular, word depends
only on stamp, arch only on tone).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter

variable {n m l : ℕ}

structure Pin (m n l : ℕ) where
  pin : Sq m → Sq n → Option (Sq l)

namespace Pin

def col (n) : Pin n 1 n := ⟨fun i _ => some i⟩
def row (n) : Pin 1 n n := ⟨fun _ j => some j.swap⟩
def op (n) : Pin n n n := ⟨fun i j => if i.2 = j.2 then some (i.1,j.1) else none⟩
def scalar (n) : Pin n n 1 := ⟨fun i j => if i = j then some sole else none⟩

variable {R : Type} [CommRing R] (p : Pin m n l)

def cut : Tabloid l R →ₗ[R] Clip m n R where
  toFun X := Matrix.of fun i j => (p.pin i j).elim 0 (fun a => X a.1 a.2)
  map_add' _ _ := Matrix.ext fun i j => by
    simp only [Matrix.of_apply, Matrix.add_apply]
    cases p.pin i j <;> simp
  map_smul' _ _ := Matrix.ext fun i j => by
    simp only [Matrix.of_apply, Matrix.smul_apply]
    cases p.pin i j <;> simp

lemma cut_apply (X : Tabloid l R) (i j) :
    p.cut X i j = (p.pin i j).elim 0 (fun a => X a.1 a.2) := rfl

lemma cut_map {S : Type} [CommRing S] (f : R →+* S) (X : Tabloid l R) :
    (p.cut X).map f = p.cut (X.map f) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply,cut_apply,cut_apply]
  cases p.pin i j <;> simp

lemma col_cut (X : Tabloid n R) :
    (col n).cut X = colPin X := rfl

lemma row_cut (X : Tabloid n R) :
    (row n).cut X = rowPin X := rfl

lemma op_cut (X : Tabloid n R) :
    (op n).cut X = opPin X := by
  refine Matrix.ext fun i j => ?_
  simp only [cut_apply,opPin_apply,op]
  split <;> rfl

lemma scalar_cut (n) :
    (scalar n).cut (1 : Tabloid 1 R) = 1 := by
  refine Matrix.ext fun i j => ?_
  simp [cut_apply,scalar,Matrix.one_apply]
  split <;> simp [sole]

end Pin

structure Glyph (μ : Mission) (m n : ℕ) where
  r : Face μ
  s : Turn
  c : ℤ
  p : Pin m n (rank μ r)

def Turn.sign : Turn → ℝ
| .face => 1
| .back => -1

variable {μ : Mission} {k : ℕ}

namespace Glyph

variable (G : Glyph μ m n)

def mark (g : Point μ k) : Clip m n (Sig μ.D k) :=
  twist G.c g • G.p.cut (plate G.r (G.s.flip g))

/-- Emit at a camera representative. -/
def castAt (g : Point μ k) := draft (G.mark g)

def slope := G.c + (wash μ G.r).w * G.s.sign / 2

def motif (l : μ.C.base.G) : Clip m n ℂ :=
  G.p.cut ((wash μ G.r).T (G.s.flip l))

def arch (x : ℝ) (l : μ.C.base.G) : Clip m n ℂ :=
  aura (G.slope * x) • G.motif l

def unbiased (a : μ.C.A k) : Clip m n (μ.D.W k) :=
  (μ.P.F.omega k a ^ G.c).val • G.p.cut ((wash μ G.r).V k (G.s.flip a))

lemma through {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
      (X : Clip m n R) : (x • X).map f = f x • X.map f :=
    Matrix.ext fun i j => map_mul f x (X i j)

lemma mark_arch (g : Point μ k) :
    (G.mark g).map (blur _ _) = G.arch (theta g) (timbre g) := by
  have v : theta (G.s.flip g) = G.s.sign * theta g ∧
      timbre (G.s.flip g) = G.s.flip (timbre g) := by
    cases G.s
    · exact ⟨(one_mul _).symm,rfl⟩
    · exact ⟨(neg_one_mul _).symm,rfl⟩
  rw [mark, through, show blur _ _ (twist G.c g) = _ from twist_arch g G.c,
    Pin.cut_map,plate_arch,map_smul,smul_smul, ← aura_add,v.1,v.2,
    arch,slope,add_mul]
  congr 3
  ring

lemma mark_word (g : Point μ k) :
    (G.mark g).map (bib _ _) =
      μ.D.red k (gain μ k (2 * (G.c * bias g)) *
        gain μ k ((wash μ G.r).w * bias (G.s.flip g))) • G.unbiased (sealant g) := by
  have v : sealant (G.s.flip g) = G.s.flip (sealant g) := by cases G.s <;> rfl
  rw [mark,through, show bib _ _ (twist G.c g) = _ from twist_word g G.c,
    Pin.cut_map,plate_word,map_smul,smul_smul,unbiased,v,smul_smul,map_mul,
    mul_right_comm]

lemma mark_stamp {g h : Point μ k} (e : g.1 = h.1) :
    (G.mark g).map (bib _ _) = (G.mark h).map (bib _ _) := by
  rw [mark_word,mark_word]
  cases G.s <;> simp [Turn.flip,sealant,bias,e]

lemma mark_unbiased {g : Point μ k} (e : bias g = 0) :
    (G.mark g).map (bib _ _) = G.unbiased (sealant g) := by
  have i : bias (G.s.flip g) = 0 := by
    cases G.s
    · exact e
    · exact show -bias g = 0 from by rw [e,neg_zero]
  rw [mark_word]
  simp [e,i,gain_zero]

lemma ink_eq (g : Point μ k) (i j) :
    (G.castAt g i j).2 = paint μ.D k (G.arch (theta g) (timbre g) i j) := by
  rw [← mark_arch]; rfl

lemma swatch_cont (μ) (r : Face μ) : Continuous (wash μ r).T := by
  cases r with
  | none => exact continuous_const
  | some r => exact (μ.valid.tint r).continuous

lemma swatch_bound (μ) (r : Face μ) (l i j) :
    ‖(wash μ r).T l i j‖ ≤ 1 := by
  cases r with
  | none =>
    change ‖(1 : Tabloid 1 ℂ) i j‖ ≤ _
    rw [Matrix.one_apply]
    split <;> simp
  | some r => exact (μ.valid.tint r).toArch.norm_entry ..

lemma motif_bound (l i j) : ‖G.motif l i j‖ ≤ 1 := by
  rw [motif,Pin.cut_apply]
  cases G.p.pin i j
  · simp
  · exact swatch_bound ..

lemma motif_room (l : ℕ → μ.C.base.G) (i j) :
    Room (fun k => G.motif (l k) i j) :=
  (Run.M.const (p := home) (a := 0.813) 1).lower
    (.of_forall fun _ => ⟨norm_nonneg _,motif_bound ..⟩)


lemma arch_room {x} (h : Chaste x) (l : ℕ → μ.C.base.G) (i j) :
    Room (fun k => G.arch (x k) (l k) i j) :=
  (h.room G.slope).mul (G.motif_room l i j)

lemma soft {g : ∀ k, Point μ k} (h : Muted g) :
    Writes (fun k => G.mark (g k)) :=
  fun i j => (G.arch_room h (fun k => timbre (g k)) i j).congr
    (.of_forall fun k => by beta_reduce; rw [← mark_arch]; rfl)

lemma casts {g : ∀ k, Point μ k} (h : Muted g) (p) :
    Tracks (folio μ.D) p (fun k => G.castAt (g k)) (fun k => G.mark (g k)) :=
  (G.soft h).draft

end Glyph

/-- Tolerance for pitch and camera. -/
abbrev smudge (k) := 8 * (EE 0.84 k)⁻¹

lemma smudge_n : home.N 0.835 smudge :=
  (Run.M.const _).mn (Run.N.inv (by norm_num) (by norm_num))

structure Rubbing (g h : Point μ k) : Prop where
  stamp : g.1 = h.1
  pitch : |theta g - theta h| ≤ smudge k
  motif (r : Face μ) (s : Turn) (i j) :
    ‖(wash μ r).T (s.flip (timbre g)) i j -
        (wash μ r).T (s.flip (timbre h)) i j‖ ≤ smudge k

def Rubs (g h : ∀ k, Point μ k) := ∀ᶠ k in home.f, Rubbing (g k) (h k)

private lemma aura_off (x y : ℝ) :
    ‖aura x - aura y‖ ≤ |x-y| * (Real.exp x + Real.exp y) := by
  unfold aura
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have a (x y : ℝ) : Real.exp x - Real.exp y ≤ |x-y| * (Real.exp x + Real.exp y) := by
    have b := Real.add_one_le_exp (y-x)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at b
    calc
      _ ≤ (x-y) * Real.exp x := by linarith
      _ ≤ _ := by gcongr; exact le_abs_self _; exact le_add_of_nonneg_right (by positivity)
  exact abs_le.mpr ⟨by rw [neg_le, neg_sub, abs_sub_comm, add_comm]; exact a .., a ..⟩

variable {g h : ∀ k, Point μ k}

lemma Rubs.pitch (r : Rubs g h) :
    home.N 0.835 (fun k => theta (g k) - theta (h k)) :=
  smudge_n.bound (r.mono fun _ => Rubbing.pitch)

lemma Rubs.mute (r : Rubs g h) (a : Muted g) : Muted h :=
  fun c =>
    have b := Run.M.of_limit (p := home) (a := 0.813) (r.pitch.limit.const_mul (-c)).rexp
    ((a c).mul b).congr (.of_forall fun _ => by
      beta_reduce
      rw [← Real.exp_add]
      congr 1; ring)

lemma Rubs.error (r : Rubs g h) (a : Muted g) (p c) :
    Error (folio μ.D) p (fun k => aura (c * theta (g k)) - aura (c * theta (h k))) :=
  .of_N _ ((((Run.M.const |c|).mn r.pitch.abs).nm
    (((a c).add (r.mute a c)).weaken (by norm_num))).lower
    (.of_forall fun _ => ⟨norm_nonneg _,(aura_off ..).trans_eq (by rw [← mul_sub,abs_mul])⟩))

namespace Glyph

variable (G : Glyph μ m n)

lemma motif_near {x y : Point μ k} (r : Rubbing x y) (i j) :
    ‖G.motif (timbre x) i j - G.motif (timbre y) i j‖ ≤ smudge k := by
  simp only [motif,Pin.cut_apply]
  cases G.p.pin i j
  · simpa using (abs_nonneg _).trans r.pitch
  · exact r.motif ..

lemma rub_error (r : Rubs g h) (a : Muted g) (p i j) :
    Error (folio μ.D) p (fun k => (G.mark (g k) i j).2 - (G.mark (h k) i j).2) := by
  have b : Error (folio μ.D) p (fun k =>
      G.motif (timbre (g k)) i j - G.motif (timbre (h k)) i j) :=
    .of_N _ (smudge_n.lower (r.mono fun _ e => ⟨norm_nonneg _,motif_near G e ..⟩))
  refine ((b.mul ((r.mute a).room G.slope)).add ((r.error a p G.slope).mul
    (G.motif_room (fun k => timbre (g k)) i j))).congr (.of_forall fun k => ?_)
  change _ = ((G.mark (g k)).map (blur _ _) i j) - (G.mark (h k)).map (blur _ _) i j
  simp only [mark_arch,arch,Matrix.smul_apply,smul_eq_mul]
  ring

lemma rub_cast (r : Rubs g h) (a : Muted g) (p) :
    Tracks (folio μ.D) p (fun k => G.castAt (g k)) (fun k => G.mark (h k)) := by
  intro i j
  have b := G.casts a p i j
  refine ⟨b.known, r.mono fun _ e => ?_,
    (b.error.add (G.rub_error r a p i j)).congr (.of_forall fun _ => sub_add_sub_cancel ..)⟩
  exact congrArg (fun X => X i j) (G.mark_stamp e.stamp)

end Glyph

/-- Principal. -/
abbrev primary (r : Face μ) (c : ℤ) : Glyph μ (rank μ r) 1 :=
  ⟨r,.face,c,Pin.col _⟩

/-- Fax / row. -/
abbrev chirp (r : Face μ) (e : ℤ) : Glyph μ 1 (rank μ r) :=
  ⟨r,.back,-e,Pin.row _⟩

/-- D interface kick. -/
abbrev burin (r : Face μ) (e : ℤ) : Glyph μ (rank μ r) (rank μ r) :=
  ⟨r,.back,e,Pin.op _⟩

/-- Operator (relative and axis). -/
abbrev brush (r : Face μ) (e : ℤ) : Glyph μ (rank μ r) (rank μ r) :=
  ⟨r,.face,-e,Pin.op _⟩

/-- Scalar. -/
abbrev pulse (μ : Mission) (n : ℕ) (e : ℤ) : Glyph μ n n :=
  ⟨none,.face,-e,Pin.scalar _⟩

lemma primary_mark (r c) (x : Point μ k) :
    (primary r c).mark x = twist c x • colPin (plate r x) := rfl

lemma chirp_mark (r c) (x : Point μ k) :
    (chirp r c).mark x = twist (-c) x • rowPin (plate r x⁻¹) := rfl

lemma burin_mark (r c) (x : Point μ k) :
    (burin r c).mark x = twist c x • opPin (plate r x⁻¹) :=
  congrArg (_ • ·) (Pin.op_cut _)

lemma brush_mark (r c) (x : Point μ k) :
    (brush r c).mark x = twist (-c) x • opPin (plate r x) :=
  congrArg (_ • ·) (Pin.op_cut _)

lemma pulse_mark (n c) (x : Point μ k) :
    (pulse μ n c).mark x = twist (-c) x • (1 : Clip n n _) := by
  simp only [Glyph.mark,pulse]
  rw [plate_none,Pin.scalar_cut]

lemma primary_none (c) (x : Point μ k) :
    (primary (μ := μ) none c).mark x = crest 1 (twist c x) := by
  rw [primary_mark,plate_none]
  have b : colPin (1 : Tabloid 1 (Sig μ.D k)) = 1 := by
    refine Matrix.ext fun i j => ?_
    simp [colPin,Matrix.one_apply,Subsingleton.elim i j,Subsingleton.elim j.1 j.2]
  exact congrArg (_ • ·) b


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
