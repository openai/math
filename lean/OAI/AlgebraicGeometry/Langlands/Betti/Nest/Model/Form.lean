module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Cartan
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Cohom
public import OAI.AlgebraicGeometry.Langlands.Betti.LocalExact.Local
import OAI.AlgebraicGeometry.Langlands.Betti.PartitionForm

/-! # Forms as Cartan model -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.Model

open EtaleTheory Form Filter Topology

abbrev C := Ab.of (ULift.{1} ℂ)

def product : C →+ C →+ C := bi (· * ·) add_mul mul_add

variable (X : Type) [TopologicalSpace X] [PlotSpace X]

/-- Forms vanishing as germs. -/
def ker (i) (x : X) : AddSubgroup ((cx X).cx.X i) where
  carrier := {u | ∀ᶠ y in 𝓝 x, Agree (val u) 0 y}
  zero_mem' := .of_forall fun _ => agree_refl _ _
  add_mem' {u v} h g := (h.and g).mono fun _ e => by
    simpa only [map_add, add_zero] using e.1.add e.2
  neg_mem' {u} h := h.mono fun _ e => by
    simpa only [map_neg, zero_sub, neg_zero] using (agree_refl 0 _).sub e

lemma mem {i x u} : u ∈ ker X i x ↔ ∀ᶠ y in 𝓝 x, Agree (val u) 0 y := .rfl

def model : Cartan X C product where
  F := (cx X).cx
  prod := (pairCx X).p
  inc := .mk' (fun a => constMap X a.down) (fun _ _ => map_add _ _ _)
  d_inc a := d_constMap _ _
  inc_mul a b := val_injective (by
    change (a.down * b.down) • (1 : Form X) = (a.down • 1) * (b.down • 1)
    rw [smul_mul_assoc, one_mul, mul_smul])
  ker := ker X
  loose _ _ _ h := eventually_eventually_nhds.mpr h
  ker_d _ _ _ h := ((mem X).mp h).eventually_nhds.mono fun _ e => by
    simpa only [val_d, map_zero] using agree_d e
  ker_left _ _ _ v h := ((mem X).mp h).mono fun _ e => by
    simpa only [val_pairCx, zero_mul] using e.mul (agree_refl (val v) _)
  ker_right _ _ u _ h := ((mem X).mp h).mono fun _ e => by
    simpa only [val_pairCx, mul_zero] using (agree_refl (val u) _).mul e

private def via (i : ℕ) (u : (cx X).cx.X 0) :
    ((model X).G i).Arrow ((model X).G i) id where
  cont := continuous_id
  a := (model X).prod.cup (Nat.zero_add i) u
  mem x v := (model X).ker_right _ x u v

/-- The germ pieces are fine by multiplying by a smooth partition. -/
private lemma fine [Nice X] (i : ℕ) : ((model X).G i).Fine := by
  intro I _ s o k
  obtain ⟨f, hf, h⟩ :=
    psmooth_partition s o (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (k x))
  let u (j) := ofGrade (hf.piece j) (cR_mem_grade _)
  refine ⟨fun j => via X i (u j), ?_, ?_⟩
  · intro a
    apply val_injective
    refine (map_sum val (fun j => (via X i (u j)).a a) Finset.univ).trans ?_
    change ∑ j, hf.piece j * val a = val a
    rw [← Finset.sum_mul, hf.piece_sum, one_mul]
  · intro j x hx
    have hi : u j ∈ ker X 0 x := by
      rw [mem]
      have g : x ∉ (hf.piece j).supp := by
        rw [hf.piece_supp]; exact fun e => hx (h j e)
      exact Eventually.mono ((hf.piece j).closed_supp.isOpen_compl.mem_nhds g)
        (fun _ e => off_supp e)
    exact ((model X).loose 0 (u j) x hi).mono (fun y e a =>
      (model X).ker_left _ y (u j) a e)

private lemma sub_mem {i x} {u v : (cx X).cx.X i}
    (h : ∀ᶠ y in 𝓝 x, Agree (val u) (val v) y) :
    u - v ∈ ker X i x := by
  rw [mem, map_sub]
  exact h.mono fun _ e => by simpa only [sub_self] using e.sub (agree_refl (val v) _)

lemma good [Nice X] (h : LocalExact) : (model X).Good where
  separated i u hu := val_injective (eq_of_agree fun x => ((mem X).mp (hu x)).self_of_nhds)
  fine := fine X
  inj x a ha := by
    have e : Agree (a.down • 1) 0 x := ((mem X).mp ha).self_of_nhds
    apply ULift.ext
    simpa using (e rfl (plot_const x (0 : V 0)))
  constants x u hu := by
    obtain ⟨c, hc⟩ := h.const (val_grade u) ((mem X).mp hu)
    exact ⟨⟨c⟩, sub_mem X hc⟩
  exact x i u hu := by
    obtain ⟨b, hb, e⟩ := h.exact (val_grade u) ((mem X).mp hu)
    exact ⟨ofGrade b hb, sub_mem X e⟩

variable {X} {Y : Type} [TopologicalSpace Y] [PlotSpace Y] {f : Y → X}

private lemma agree_anti (hf : Anti f) {u v : Form X} {y} (h : Agree u v (f y)) :
    Agree (antiPull hf u) (antiPull hf v) y := by
  rintro n p z rfl hp
  rw [ev_antiPull hf u hp, ev_antiPull hf v hp]
  exact congrArg _ (h (by simp) (hf.plot hp))

private def hol (hf : Holo f) : (model X).Map (model Y) f where
  cont := hf.continuous
  map := (pullCx hf).f
  ker i y u hu := by
    refine (mem Y).mpr ((hf.continuous.continuousAt.eventually ((mem X).mp hu)).mono fun _ e => ?_)
    have k := e.pull hf
    rw [map_zero] at k
    exact k
  inc _ := pullCx_constMap hf _

private def anti (hf : Anti f) : (model X).Map (model Y) f where
  cont := hf.continuous
  map := (antiPullCx hf).f
  ker i y u hu := by
    refine (mem Y).mpr ((hf.continuous.continuousAt.eventually ((mem X).mp hu)).mono fun _ e => ?_)
    have k := agree_anti hf e
    rw [map_zero] at k
    exact k
  inc _ := antiPullCx_constMap hf _

variable [Nice X] [Nice Y] [CompactSpace X] [CompactSpace Y] (h : LocalExact) {i j k : ℕ}

/-- Nested germs → forms comparison via Cartan. -/
def compare (h : LocalExact) (i) : (T X C).H i ≃+ Form.H X i :=
  (good X h).compare i

lemma pull_compare (hf : Holo f) (u) :
    Form.pullH hf i (compare h i u) =
      compare h i ((T.pull C hf.continuous).H i u) :=
  (hol hf).natural (good X h) (good Y h) u

lemma anti_compare (hf : Anti f) (u) :
    Form.antiPullH hf i (compare h i u) =
      compare h i ((T.pull C hf.continuous).H i u) :=
  (anti hf).natural (good X h) (good Y h) u

lemma product_compare (e : i + j = k) (u v) :
    compare h k ((T.pair X product).H e u v) =
      (Form.H X).cup e (compare h i u) (compare h j v) :=
  (good X h).product ..

lemma unit_compare (a : ℂ) :
    compare h 0 (T.unit X C ⟨a⟩) = a • (Form.H X).one :=
  (good X h).unit _

end OAI.AlgebraicGeometry.Langlands.Betti.Nest.Model
