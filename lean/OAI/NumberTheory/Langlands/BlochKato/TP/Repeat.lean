module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Floater

/-! # Repeating a feedback round -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Studio.Fabric DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {K L : Set D} {p q r s t a b c : D}

namespace Studio.Fabric.Op

def loops (m : Op F F K r) : (k : ℕ) → Op F F K (k • r)
  | 0 => (id F K).pay (zero_smul ..).symm.le
  | k+1 => (m.comp (loops m k)).pay (succ_nsmul ..).symm.le

lemma restrict_loops (m : Op F F K r) (h : F.Covers K L) (k : ℕ) :
    (m.loops k).restrict h = (m.restrict h).loops k := by
  induction k with
  | zero => rw [loops, loops, restrict_pay, restrict_id]
  | succ k ih => rw [loops, loops, restrict_pay, restrict_comp _ _ h h, ih]

lemma cut_loops (m : Op F F K r) (h : K ⊆ L) (k : ℕ) :
    (m.loops k).cut h = (m.cut h).loops k :=
  m.restrict_loops _ _

/-- Vertical actions on source and target intertwine a horizontal operation. -/
def Rhyme (f : Op F G K r) (m : Op F F K p) (n : Op G G K p) : Prop :=
  n.comp f = (f.comp m).pay (add_comm ..).le


namespace Rhyme

variable {f : Op F G K r} {m : Op F F K p} {n : Op G G K p}

lemma trivial (f : Op F G K r) : f.Rhyme (id F K) (id G K) := by
  rw [Rhyme,id_comp,comp_id,pay_pay]

lemma pay (h : f.Rhyme m n) (l : p ≤ q) : f.Rhyme (m.pay l) (n.pay l) := by
  rw [Rhyme] at *
  rw [pay_comp,comp_pay,h,pay_pay,pay_pay]

private lemma comp_assoc' {H I : Fabric R D} (h : Op H I K t) (g : Op G H K s)
    (f : Op F G K r) :
    h.comp (g.comp f) = ((h.comp g).comp f).pay (add_assoc ..).symm.le := by
  rw [comp_assoc, pay_pay, pay_refl]

lemma comp {m' : Op F F K q} {n' : Op G G K q}
    (h' : f.Rhyme m' n') (h : f.Rhyme m n) : f.Rhyme (m'.comp m) (n'.comp n) := by
  unfold Rhyme at *
  rw [comp_assoc, h, comp_pay, comp_assoc', h', pay_comp, comp_assoc]
  simp only [pay_pay]

lemma loops (h : f.Rhyme m n) (k : ℕ) : f.Rhyme (m.loops k) (n.loops k) := by
  induction k with
  | zero => exact (trivial f).pay _
  | succ k ih => exact (h.comp ih).pay _

lemma square (h : f.Rhyme m n) (h₁ : a+r ≤ b) (h₂ : b+p ≤ c)
    (h₃ : a+p ≤ t) (h₄ : t+r ≤ c) :
    (n.map h₂).comp (f.map h₁) = (f.map h₄).comp (m.map h₃) := by
  unfold Rhyme at h
  rw [← comp_map, ← comp_map, h]
  rfl

lemma squareH (h : f.Rhyme m n) (h₁ : a+r ≤ b) (h₂ : b+p ≤ c)
    (h₃ : a+p ≤ t) (h₄ : t+r ≤ c) (j : ℤ) (x) :
    (n.map h₂).H j ((f.map h₁).H j x) = (f.map h₄).H j ((m.map h₃).H j x) :=
  by simpa using congrArg (fun u => u.H j x) (h.square h₁ h₂ h₃ h₄)

lemma diagH {e : Op F F K 0} (h : e.Rhyme m m) (l : a+p ≤ b) (j : ℤ) (x) :
    (m.map l).H j ((e.diag a).H j x) = (e.diag b).H j ((m.map l).H j x) :=
  h.squareH ..

lemma WdiagR {M : Op F F ∅ p} {e : Op F F ∅ 0} (h : e.Rhyme M M)
    (l : a+p ≤ b) (x : F.W a) :
    M.Wmap l (Wdiag a e x) = Wdiag b e (M.Wmap l x) := by
  change M.Wmap l (e.Wmap (add_zero a).le x) = e.Wmap (add_zero b).le _
  unfold Rhyme at h
  rw [← comp_Wmap, ← comp_Wmap, h, pay_Wmap]

end Rhyme

end Studio.Fabric.Op


namespace Regen

lemma diag_project (e : Op F F K 0) (idem : e*e = e) (j : ℤ) (x) :
    (e.diag a).H j ((e.diag a).H j x) = (e.diag a).H j x := by
  have h : (e.diag a).comp (e.diag a) = e.diag a :=
    (Op.mul_diag e e _).symm.trans (congrArg (fun z => Op.diag z a) idem)
  simpa using congrArg (fun u => u.H j x) h

lemma Hit.paste {m : Op F F ∅ p} {n : Op F F ∅ q} {e : Op F F ∅ 0}
    (idem : e*e = e) (comm : e.Rhyme n n)
    {h₁ : a+p ≤ b} {h₂ : b+q ≤ c}
    (hn : Hit n e h₂) (hm : Hit m e h₁) (h : a+(p+q) ≤ c) :
    Hit (n.comp m) e h := by
  intro y
  obtain ⟨z,hz⟩ := hn y
  obtain ⟨x,hx⟩ := hm z
  refine ⟨x,?_⟩
  rw [Op.comp_map _ _ h₁ h₂]
  simp only [Hom.comp_H,LinearMap.comp_apply,hx,comm.diagH,hz,diag_project e idem]


lemma hit_rep {m : Op F F ∅ p} {e : Op F F ∅ 0}
    (idem : e*e = e) (comm : e.Rhyme m m) (k : ℕ)
    (step : ∀ i < k, Hit m e (le_refl (a+i•p+p))) :
    Hit (m.loops k) e (le_refl (a+k•p)) := by
  induction k with
  | zero =>
    have id (t) (eq : t = a) :
        Hit (Op.id F ∅) e (by simp [eq] : a+0 ≤ t) := by
      subst t
      intro y
      change ∃ x, ((Op.id F ∅).diag a).H 1 x = _
      rw [Op.id_diag]
      exact ⟨(e.diag a).H 1 y,by simp⟩
    exact id _ (by simp)
  | succ k ih =>
    have last : ∀ t (h : a+k•p+p = t), Hit m e h.le := by
      rintro _ rfl
      exact step _ (by omega)
    exact Hit.paste idem comm (last _ (by rw [succ_nsmul,add_assoc]))
      (ih fun i hi => step _ (by omega)) (by rw [succ_nsmul])

lemma Hit.extend {m : Op F F ∅ p} {e : Op F F ∅ 0}
    {h₁ : a+p ≤ b} {h₂ : b+0 ≤ c}
    (idem : e*e = e) (hm : Hit m e h₁)
    (he : Hit (Op.id F ∅) e h₂) (h : a+p ≤ c) : Hit m e h :=
    by
      have h0 := Hit.paste idem (Op.Rhyme.trivial e) he hm (by simpa)
      rw [Op.id_comp] at h0
      exact h0


def Drip (m : Op F F K p) (e : Op F F K 0) (h : a+p ≤ b) : Prop :=
  ∀ x, ∃ y, (m.map h).H 0 x = (e.diag b).H 0 y

lemma Drip.raise {m : Op F F K p} {e : Op F F K 0} {h : a+p ≤ b}
    (w : Drip m e h) (l : b ≤ c) : Drip m e (h.trans l) := by
  intro x
  obtain ⟨y,hy⟩ := w x
  refine ⟨(F.up K l).H 0 y, ?_⟩
  rw [← m.post h l, Hom.comp_H, LinearMap.comp_apply, hy, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← Hom.comp_H, ← Hom.comp_H]
  unfold Op.diag
  rw [e.post,e.pre]

private lemma diag_mul (e e' : Op F F K 0) (x) :
    ((e*e').diag a).H 0 x = (e.diag a).H 0 ((e'.diag a).H 0 x) := by
  rw [Op.mul_diag]; change (((e.diag a).comp (e'.diag a)).H 0) x = _; rw [Hom.comp_H]; rfl

private lemma comm_diag_pow {m : Op F F K p} {e : Op F F K 0} (h : e.Rhyme m m)
    (l : a+p ≤ b) (k : ℕ) (x) :
    (m.map l).H 0 (((e^k).diag a).H 0 x) =
      ((e^k).diag b).H 0 ((m.map l).H 0 x) := by
  induction k with
  | zero => rw [pow_zero, Op.one_eq, Op.id_diag, Op.id_diag]; simp
  | succ k ih => rw [pow_succ', diag_mul, diag_mul, h.diagH, ih]


lemma drip_rep {m : Op F F K p} {e : Op F F K 0}
    (comm : e.Rhyme m m) (k : ℕ)
    (step : ∀ i < k, Drip m e (le_refl (a+i•p+p)))
    (h : a+k•p ≤ b) : Drip (m.loops k) (e^k) h := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero, Op.one_eq]
    intro x; rw [Op.id_diag]
    simp
  | succ k ih =>
    intro x
    obtain ⟨y,hy⟩ := ih (fun i hi => step i (by omega)) le_rfl x
    have last : a+k•p+p ≤ b := by simpa only [succ_nsmul,add_assoc] using h
    obtain ⟨z,hz⟩ := (step k (by omega)).raise last y
    refine ⟨z,?_⟩
    rw [Op.loops, Op.pay_map, Op.comp_map m _ le_rfl last, Hom.comp_H,
      LinearMap.comp_apply, hy, comm_diag_pow comm, hz, pow_succ, diag_mul]

end Regen
end OAI.NumberTheory.Langlands.BlochKato.TP

