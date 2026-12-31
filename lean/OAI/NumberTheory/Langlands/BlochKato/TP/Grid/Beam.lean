module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Assemble

/-!
# Transport between a batch and its screen
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P]
variable {X : World P S} {A : System X}

namespace Model

variable {s : Space P S} {E : Point} {M : Model s E}
variable {I : Type} {x : ℕ} {g : I → Finset P}

/-- Equations for transport. -/
def Beam (M : Model s E) (x : ℕ) {g : I → Finset P}
    (z : I → M.V) (w : Spot g → M.V) : Prop :=
  ∀ j, w j - z j.i ∈ M.ker x j.m 0

variable {z z' : I → M.V} {w w' : Spot g → M.V}

theorem Beam.add (h : M.Beam x z w) (h' : M.Beam x z' w') :
    M.Beam x (z + z') (w + w') := by
  intro j
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact Submodule.add_mem _ (h j) (h' j)

theorem Beam.smul (h : M.Beam x z w) (r : E.R) :
    M.Beam x (r • z) (r • w) := by
  intro j
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]
  exact Submodule.smul_mem _ r (h j)

namespace OK

variable [PartialOrder S] [Turn S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable (ok : M.OK)
include ok

theorem beam_thin {c : Spot g → Twist P S}
    (ht : ∀ j, s.Thin x j.m (c j))
    (hz : ∀ j : Spot g, z j.i ∈ M.mist x j.m (c j)) :
    ∃ w : Spot g → M.V, (∀ j, w j ∈ M.W (c j)) ∧ M.Beam x z w := by
  have h (j) : ∃ w ∈ M.W (c j), w - z j.i ∈ M.ker x j.m 0 := by
    specialize hz j
    rw [ok.mist_thin (ht j)] at hz
    obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp hz
    exact ⟨w,hw,by simpa [← e] using Submodule.neg_mem _ hv⟩
  choose w hw hz using h
  exact ⟨w,hw,hz⟩

theorem beam_from {d : I → Twist P S}
    (hd : ∀ i, s.High (d i)) (hg : ∀ i, Apart (g i))
    (hf : ∀ j : Spot g, Agree x j.m (d j.i) 0)
    (hp : ∀ i, s.price (g i) ≤ s.bed.w (d i) x)
    (hw : ∀ j, w j ∈ M.mist x j.m (d j.i)) :
    ∃ z : I → M.V, (∀ i, z i ∈ M.W (d i)) ∧ M.Beam x z w := by
  classical
  let t (i m) := if hm : m ∈ g i then w ⟨i,m,hm⟩ else 0
  have h (i m) (hm : m ∈ g i) : t i m ∈ M.ker x m (d i) ⊔ M.W (d i) := by
    have h' : Agree x m (d i) 0 := hf ⟨i,m,hm⟩
    rw [M.ker_eq h', ← ok.mist_wide (hd i) h' ((ok.space.price_le (hg i) hm).trans (hp i))]
    simpa [t, hm] using hw ⟨i,m,hm⟩
  choose z hz hw using fun i ↦ ok.interpolate (hd i) (hg i) (hp i) _ (h i)
  refine ⟨z, hz, fun j ↦ M.ker_mono (hf j) ?_⟩
  simpa [t, j.mem] using Submodule.neg_mem _ (hw j.i j.m j.mem)

end OK
end Model

variable {I : ℕ → Type}

namespace System

def Beam (A : System X) (x : ℕ) {g : Mesh I P}
    (z : A.ambient I) (w : A.ambient (Expand g)) : Prop :=
  ∀ᶠ ω in X.T.env, (A.stage _).Beam x (X.T.rep z ω) (X.T.rep w ω)

variable {x : ℕ} {d : Plan P S I} {g : Mesh I P} {c : Plan P S (Expand g)}
variable {z z' : A.ambient I} {w w' : A.ambient (Expand g)}

theorem Beam.add (h : A.Beam x z w) (h' : A.Beam x z' w') :
    A.Beam x (z + z') (w + w') := by
  filter_upwards [h, h', X.T.rep_add z z', X.T.rep_add w w'] with ω h h' e e'
  rw [e,e']
  exact h.add h'

theorem Beam.smul (h : A.Beam x z w) (r : X.T.target.R) :
    A.Beam x (r • z) (r • w) :=
  transfer_smul X.T (fun n ↦ (A.stage n).Beam x)
    (fun _ _ _ h ↦ h.smul) (fun _ _ _ _ _ h ↦ h.add) h r

theorem beam_zero : A.Beam x (g := g) 0 0 := by
  filter_upwards [X.T.rep_zero (X := fun n ↦ I n → (A.stage n).V),
    X.T.rep_zero (X := fun n ↦ Expand g n → (A.stage n).V)] with ω h h'
  rw [h,h']
  intro j
  simp

theorem Beam.neg (h : A.Beam x z w) : A.Beam x (-z) (-w) := by simpa using h.smul (-1)

theorem Beam.sub (h : A.Beam x z w) (h' : A.Beam x z' w') :
    A.Beam x (z - z') (w - w') := by simpa [sub_eq_add_neg] using h.add h'.neg

omit [Lattice P] in
theorem repeat_spots (g : Mesh I P) (z : A.ambient I) :
    ∃ r : A.ambient (Expand g), ∀ᶠ ω in X.T.env, ∀ j, X.T.rep r ω j = X.T.rep z ω j.i :=
  transfer_witness X.T (fun n z (r : Expand g n → (A.stage n).V) ↦ ∀ j, r j = z j.i)
    (fun _ _ _ h c j ↦ congrArg (c • ·) (h j)) z (Eventually.of_forall fun _ ↦ ⟨_, fun _ ↦ rfl⟩)

namespace OK

variable [PartialOrder S] [Turn S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable (ok : A.OK)
include ok

theorem beam (h : A.Screen x d c) (hz : z ∈ A.w d) : ∃ w ∈ A.w c, A.Beam x z w := by
  obtain ⟨r, hr⟩ := repeat_spots g z
  have hc : r ∈ A.cloud x c := by
    rw [← h.cloud, mem_cloud]
    filter_upwards [hr, X.pull h.view.tall, X.pull h.view.fresh, mem_w.mp hz]
      with ω hr hd hf hz j
    rw [hr]
    exact (ok.stage _).le_mist (hd _).broad (hf j) (hz _)
  let R := fun n z (w : Expand g n → (A.stage n).V) ↦
    (∀ j, w j ∈ (A.stage n).W (c n j)) ∧ (A.stage n).Beam x z w
  obtain ⟨w, hw⟩ := transfer_witness X.T R
    (fun _ _ _ h a ↦ ⟨fun j ↦ Submodule.smul_mem _ a (h.1 j), h.2.smul a⟩) z (by
      filter_upwards [hr, mem_cloud.mp hc, X.pull h.view.thin] with ω hr hc ht
      exact (ok.stage _).beam_thin ht (fun j ↦ (hr j) ▸ hc j))
  exact ⟨w, mem_w.mpr (hw.mono fun _ h ↦ h.1), hw.mono fun _ h ↦ h.2⟩

theorem from_beam (h : A.Screen x d c) (hp : X.s.Cheap x d g)
    (hw : w ∈ A.w c) : ∃ z ∈ A.w d, A.Beam x z w := by
  have hc : w ∈ A.cloud x (onSpots g d) := by
    rw [h.cloud, mem_cloud]
    filter_upwards [mem_w.mp hw, X.pull h.view.thin] with ω hw ht j
    exact (ok.stage _).le_mist (ht j).high.broad (ht j).fresh (hw j)
  let R := fun n (w : Expand g n → (A.stage n).V) (z : I n → (A.stage n).V) ↦
    (∀ i, z i ∈ (A.stage n).W (d n i)) ∧ (A.stage n).Beam x z w
  obtain ⟨z, hz⟩ := transfer_witness X.T R
    (fun _ _ _ h a ↦ ⟨fun i ↦ Submodule.smul_mem _ a (h.1 i), h.2.smul a⟩) w (by
      filter_upwards [X.pull h.view.tall, X.pull h.view.nets, X.pull h.view.fresh,
        X.pull hp, mem_cloud.mp hc] with ω hd hg hf hp hc
      exact (ok.stage _).beam_from hd hg hf hp hc)
  exact ⟨z, mem_w.mpr (hz.mono fun _ h ↦ h.1), hz.mono fun _ h ↦ h.2⟩

theorem beam_unique (h : A.Screen x d c)
    (hw : w ∈ A.w c) (hw' : w' ∈ A.w c)
    (b : A.Beam x z w) (b' : A.Beam x z w') : w = w' := by
  apply X.T.ext
  filter_upwards [mem_w.mp hw, mem_w.mp hw', b, b', X.pull h.view.thin]
    with ω hw hw' b b' ht
  refine funext fun j ↦ sub_eq_zero.mp ((ok.stage _).thin_detect (ht j)
    (Submodule.sub_mem _ (hw j) (hw' j)) ?_)
  simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ (b j) (b' j)

theorem from_unique (h : A.Screen x d c) (hp : X.s.Exact x d g)
    (hz : z ∈ A.w d) (hz' : z' ∈ A.w d)
    (b : A.Beam x z w) (b' : A.Beam x z' w) : z = z' := by
  apply X.T.ext
  filter_upwards [mem_w.mp hz, mem_w.mp hz', b, b', X.pull h.view.tall, X.pull h.view.nets,
    X.pull h.view.fresh, X.pull hp] with ω hz hz' b b' hd hg hf hp
  refine funext fun i ↦ sub_eq_zero.mp ((ok.stage _).detect_many (hd i) ⟨hg i, hp i⟩
    (Submodule.sub_mem _ (hz i) (hz' i)) (fun m hm ↦ ?_))
  apply Model.ker_mono _ (hf ⟨i,m,hm⟩).symm
  simpa only [sub_sub_sub_cancel_left] using
    Submodule.sub_mem _ (b' ⟨i,m,hm⟩) (b ⟨i,m,hm⟩)

theorem iso_beam (h : A.Screen x d c) (hp : X.s.Exact x d g) :
    ∃ e : A.w d ≃ₗ[X.T.target.R] A.w c, ∀ z : A.w d, A.Beam x z.1 (e z).1 := by
  have hf (z : A.w d) : ∃ w : A.w c, A.Beam x z.1 w.1 := by
    obtain ⟨w, hw, b⟩ := ok.beam h z.2
    exact ⟨⟨w, hw⟩, b⟩
  have hf' (w : A.w c) : ∃ z : A.w d, A.Beam x z.1 w.1 := by
    obtain ⟨z, hz, b⟩ := ok.from_beam h hp.cheap w.2
    exact ⟨⟨z, hz⟩, b⟩
  choose f b using hf
  choose f' b' using hf'
  exact ⟨{
    toFun := f
    map_add' := fun z z' ↦ Subtype.ext (ok.beam_unique h (f _).2 (f z + f z').2 (b _)
      ((b z).add (b z')))
    map_smul' := fun a z ↦ Subtype.ext (ok.beam_unique h (f _).2 (a • f z).2 (b _) ((b z).smul a))
    invFun := f'
    left_inv := fun z ↦ Subtype.ext (ok.from_unique h hp (f' _).2 z.2 (b' _) (b z))
    right_inv := fun w ↦ Subtype.ext (ok.beam_unique h (f _).2 w.2 (b _) (b' w))
  }, b⟩

end OK
end System

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
