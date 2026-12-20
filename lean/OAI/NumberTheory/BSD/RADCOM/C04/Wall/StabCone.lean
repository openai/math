module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Shift
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Descend
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Cocone

/-!
# Resolving a system by shifted copies of another
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep
open Sheet Sheet.Arr Sheet.Ob Filter
namespace Stab

variable {J : Type} {C : Sheet} {W V Z : WallRep C J} {D : WallDom}
  {A B H : HMat ℕ} {p q r : Wall J} {f g : HMat ℕ → C.Arr}
  {x z : ℕ → HMat ℕ → C.Arr} {Y : HMat ℕ → C.Ob}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C}

/-- nth stage. -/
def stage (r : Wall J) (A : HMat ℕ) (n : ℕ) : HMat ℕ :=
  n • r.wt + A

@[simp] theorem stage_zero (r : Wall J) (A : HMat ℕ) :
    stage r A 0 = A := by simp [stage]

theorem stage_add (r : Wall J) (A B : HMat ℕ) (n : ℕ) :
    stage r (A+B) n = stage r A n + B := (add_assoc ..).symm

theorem stage_succ (r : Wall J) (A : HMat ℕ) (n : ℕ) :
    stage r A (n+1) = stage r A n + r.wt := by
  unfold stage; rw [succ_nsmul, add_right_comm]

theorem stage_add_nsmul (r : Wall J) (A : HMat ℕ) (k n : ℕ) :
    stage r (stage r A k) n = stage r A (n+k) := by
  simp [stage, add_nsmul, add_assoc]

theorem shift (dc : D.Closed) (hr : D.Step r) (n : ℕ) : D.Shift D (n • r.wt) := by
  simpa only [Wall.wt_smul] using dc.shift (dc.step_nsmul hr n)

theorem valid (dc : D.Closed) (hr : D.Step r) (hA : D.Valid A) (n : ℕ) :
    D.Valid (stage r A n) :=
  (shift dc hr n).valid hA

theorem d_on (dc : D.Closed) (hr : D.Step r) (t : W.Typed D) (hA : D.Valid A) (n : ℕ) :
    W.d r (stage r A n) :ₒ W.X (stage r A n) ⟶ W.X (stage r A (n+1)) := by
  rw [stage_succ]; exact t.on (valid dc hr hA n) hr

/-- A family of cocones. -/
structure Cones (W : WallRep C J) (D : WallDom) (r : Wall J)
    (Y : HMat ℕ → C.Ob) (x : ℕ → HMat ℕ → C.Arr) : Prop where
  cone {A : HMat ℕ} : D.Valid A →
    Cocone (fun n => W.X (stage r A n)) (fun n => W.d r (stage r A n))
      (Y A) (fun n => x n A)

theorem Cones.on (h : Cones W D r Y x) (hA : D.Valid A) (n : ℕ) :
    x n A :ₒ W.X (stage r A n) ⟶ Y A := (h.cone hA).on n

/-- Cocones compatible with walls. -/
structure Natural (W : WallRep C J) (D : WallDom) (r : Wall J)
    (V : WallRep C J) (x : ℕ → HMat ℕ → C.Arr) : Prop extends Cones W D r V.X x where
  typed : V.Typed D
  comm {A : HMat ℕ} {p : Wall J} : D.Valid A → D.Step p → ∀ n,
    x n (A+p.wt) ⊚ W.d p (stage r A n) = V.d p A ⊚ x n A

/-- An eventually epi family of cocones. -/
structure Resolution (W : WallRep C J) (D : WallDom) (r : Wall J)
    (V : WallRep C J) (x : ℕ → HMat ℕ → C.Arr) : Prop extends Natural W D r V x where
  dc : D.Closed
  hr : D.Step r
  epi {A : HMat ℕ} : D.Valid A → ∀ᶠ n in atTop, (x n A).Epi

/-- Descending an operator. -/
theorem Cones.descend (h : Cones W D r Y x) (dc : D.Closed) (hr : D.Step r)
    (hf : W.Hom D (W.shift H) f)
    (hA : D.Valid A) (hB : D.Valid (A+H))
    (epi : ∀ᶠ n in atTop, (x n A).Epi)
    (ker : ∀ᶠ n in atTop, (f (stage r A n)).map (x n A).ker ≤ (x n (A+H)).ker) :
    ∃ b, (b :ₒ Y A ⟶ Y (A+H)) ∧
      ∀ n, x n (A+H) ⊚ f (stage r A n) = b ⊚ x n A := by
  have eq (n) : H + stage r A n = stage r (A+H) n := by rw [stage_add, add_comm]
  have t (n) : f (stage r A n) :ₒ W.X (stage r A n) ⟶ W.X (stage r (A+H) n) := by
    simpa only [shift_X, eq] using hf.on (valid dc hr hA n)
  have cz : Cocone (fun n => W.X (stage r A n)) (fun n => W.d r (stage r A n))
      (Y (A+H)) (fun n => x n (A+H) ⊚ f (stage r A n)) := by
    refine ⟨fun n => (h.on hB n).comp (t n), fun n => ?_⟩
    rw [comp_assoc, stage_succ, hf.comm (valid dc hr hA n) hr,
      shift_d, eq, ← comp_assoc, (h.cone hB).comm n]
  have k : ∀ᶠ n in atTop, (x n A).ker ≤ (x n (A+H) ⊚ f (stage r A n)).ker := by
    filter_upwards [ker] with n kn
    have := h.on hA n
    have := h.on hB n
    have := t n
    rwₒ [ker_comp, ← Arr.map_le_iff_le_comap]
    exact kn
  obtain ⟨b,tb,eb⟩ := (h.cone hA).factor cz epi k
  exact ⟨b,tb,fun n => (eb n).symm⟩

theorem Natural.hom (h : Natural W D r V x) (n : ℕ) :
    (W.shift (n • r.wt)).Hom D V (x n) where
  on hA := h.on hA n
  comm hA hp := h.comm hA hp n

theorem Natural.initial (h : Natural W D r V x) : W.Hom D V (x 0) := by
  simpa using h.hom 0

namespace Resolution

variable (h : Resolution W D r V x)
include h

theorem valid (hA : D.Valid A) (n : ℕ) : D.Valid (stage r A n) :=
  Stab.valid h.dc h.hr hA n

theorem shift (n : ℕ) : D.Shift D (n • r.wt) := Stab.shift h.dc h.hr n

theorem laws (l : W.Laws D) : V.Laws D := by
  apply laws_test h.dc h.typed
  intro A B a b hA _ _ _ ep _
  obtain ⟨n,e⟩ := (h.epi hA).exists
  have := h.on hA n
  exact e.cancel (by wt) (by wt) (ep (l.shift (h.shift n)) (h.hom n))

theorem cover (cv : W.Cover D) : V.Cover D := by
  apply cover_test h.dc h.typed
  intro A B hA hB _
  obtain ⟨n,e⟩ := ((h.epi hA).and (h.epi hB)).exists
  exact ⟨_,_,cv.shift (h.shift n), h.hom n, e⟩

theorem factor (hz : Natural W D r Z z)
    (ker : ∀ ⦃A⦄, D.Valid A → ∀ᶠ n in atTop, (x n A).ker ≤ (z n A).ker) :
    ∃ g, V.Hom D Z g ∧ ∀ ⦃A⦄, D.Valid A → ∀ n, g A ⊚ x n A = z n A := by
  have : Nonempty C.Arr := ⟨(0 : C.Ob).id⟩
  choose! g tg cg using fun (A) (hA : D.Valid A) =>
    (h.cone hA).factor (hz.cone hA) (h.epi hA) (ker hA)
  refine ⟨g, ⟨fun hA => tg _ hA, ?_⟩, fun A => cg A⟩
  intro A p hA hp
  obtain ⟨n,e⟩ := (h.epi hA).exists
  have := h.on hA n
  have := tg A hA
  have := h.typed.on hA hp
  apply e.cancel (by wt) (by wt)
  rw [comp_assoc, ← h.comm hA hp, ← comp_assoc, cg _ (h.dc.step hA hp),
    hz.comm hA hp, comp_assoc, cg _ hA]


theorem mark [T.BasicLaws]
    (pc : D.MarkClosed P) (ml : W.MarkLaws D P m)
    (ker : ∀ ⦃A H s⦄, D.Valid A → P H → s ∈ T.H H → ∀ᶠ n in atTop,
      (m H (stage r A n) s).map (x n A).ker ≤ (x n (A+H)).ker) :
    ∃ m', V.MarkLaws D P m' ∧ m.Intertwine D P m' (x 0) ∧
      (W.MarkCover D P m → V.MarkCover D P m') ∧
      (∀ [C.Linear KB], W.MarkLinear D m → V.MarkLinear D m') := by
  have : Nonempty C.Arr := ⟨(0 : C.Ob).id⟩
  choose! m' tm cm using fun (H A s) (hA : D.Valid A) (hH : P H) (hs : s ∈ T.H H) =>
    h.descend h.dc h.hr (ml.markHom hH hs) hA (pc.valid hA hH)
      (h.epi hA) (ker hA hH hs)
  have t : V.MarkTyped D P m' := ⟨fun a => tm _ _ _ a⟩
  have c (n) : (m.shift (n • r.wt)).Intertwine D P m' (x n) :=
    fun _ _ _ hA hH hs => cm _ _ _ hA hH hs n
  refine ⟨m', ?_, by simpa using c 0, ?_, ?_⟩
  · apply markLaws_test h.dc pc h.typed t
    intro A B a b hA _ _ _ ep _
    obtain ⟨n,e⟩ := (h.epi hA).exists
    have := h.on hA n
    exact e.cancel (by wt) (by wt) (ep (ml.shift (h.shift n)) (h.hom n) (c n))
  · intro cv
    apply markCover_test pc t
    intro A B hA hB _
    obtain ⟨n,e⟩ := ((h.epi hA).and (h.epi hB)).exists
    exact ⟨_,_,_,cv.shift (h.shift n), h.hom n, c n, e⟩
  · intro _ l
    apply markLinear_test pc.zero t
    intro A a b hA _ _ ep _
    obtain ⟨n,e⟩ := (h.epi hA).exists
    have := h.on hA n
    exact e.cancel (by wt) (by wt) (ep (l.shift (h.shift n)) (h.hom n) (c n))

theorem raise (hA : D.Valid A) (n : ℕ) :
    V.d r A ⊚ x (n+1) A = x n (A+r.wt) := by
  rw [← h.comm hA h.hr, stage_succ, ← stage_add,
    (h.cone (h.dc.step hA h.hr)).comm n]

theorem uniq (t : Z.Typed D) (i : Z.Inverts D r)
    (hf : V.Hom D Z f) (hg : V.Hom D Z g)
    (e : ∀ ⦃A⦄, D.Valid A → f A ⊚ x 0 A = g A ⊚ x 0 A) :
    ∀ ⦃A⦄, D.Valid A → f A = g A := by
  have all (n) : ∀ ⦃A⦄, D.Valid A → f A ⊚ x n A = g A ⊚ x n A := by
    induction n with
    | zero => exact e
    | succ n ih =>
      intro A hA
      have := hf.on hA
      have := hg.on hA
      have := t.on hA h.hr
      apply (i hA).mono.cancel (by wt) (by wt)
      rw [← comp_assoc, ← hf.comm hA h.hr, comp_assoc, h.raise hA,
        ih (h.dc.step hA h.hr),
        ← comp_assoc (h := Z.d r A), ← hg.comm hA h.hr, comp_assoc, h.raise hA]
  intro A hA
  obtain ⟨n,en⟩ := (h.epi hA).exists
  have := h.on hA n
  have := hf.on hA
  have := hg.on hA
  exact en.cancel (by wt) (by wt) (all n hA)

theorem zero (hp : D.Step p)
    (zero : ∀ ⦃A⦄, D.Valid A → W.d p A = (W.X A).zero (W.X (A+p.wt)))
    (hA : D.Valid A) :
    V.d p A = (V.X A).zero (V.X (A+p.wt)) := by
  obtain ⟨n,e⟩ := (h.epi hA).exists
  have := h.typed.on hA hp
  have := h.on hA n
  have b := h.on (h.dc.step hA hp) n
  rw [stage_add] at b
  apply e.cancel (by wt) (by wt)
  rwₒ [← h.comm hA hp, zero (h.valid hA n), comp_zero, zero_comp]
  rw [b.2, this.1]

theorem iso_of_kernel (t : W.Typed D) (hp : D.Step p) (hA : D.Valid A)
    (event : ∀ᶠ n in atTop, (W.d p (stage r A n)).Iso ∧
      (W.d p (stage r A n)).map (x n A).ker = (x n (A+p.wt)).ker) :
    (V.d p A).Iso := by
  have b := h.dc.step hA hp
  obtain ⟨n,ea,eb,i,k⟩ := ((h.epi hA).and ((h.epi b).and event)).exists
  have := h.on hA n
  have := h.on b n
  rw [stage_add] at this
  have := t.on (h.valid hA n) hp
  have := h.typed.on hA hp
  constructor
  · rwₒ [Mono, ← ea.comap_inj, ← ker_comp, ← h.comm hA hp, ker_comp,
      ← k, i.mono.comap_map, Arr.comap_bot]
  · have e := eb.comp i.epi (by wt)
    rw [h.comm hA hp] at e
    exact e.of_comp

end Resolution
end Stab
end OAI.NumberTheory.BSD.RADCOM.WallRep
