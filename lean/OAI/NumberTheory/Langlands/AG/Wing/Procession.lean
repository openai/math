module

public import OAI.NumberTheory.Langlands.AG.Wing.Pageant
public import OAI.NumberTheory.Langlands.AG.Wing.Lit

/-! # Staging a torch -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open Gr GD perfection
variable {k : Type} [Field k] [Infinite k] [StageAPI k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

lemma joint_approx (tr : Transfer k p) {X B Y : Space k} [Gr B]
    (hb : Actor B) {b : Ac B X} (hx : b.Stage)
    {a : Ac (B.perfection p) Y} {f : X.perfection p ⟶ Y}
    (hf : (b.perfection p).Equivariant a f) :
    Approximable p hf.jointAction.gd :=
  (tr (articulateMap hf.jointAction)).mp (hx.approx p hb)

lemma torchAPI [AmpleAPI] [Grass.API] [ProjB.CellAPI] [CartierAPI] [StampAPI] [ChartedAPI k]
    [ChowBM k] [Biv (Space k)] [Orientation k] [WingAPI k p]
    (tr : Transfer k p) : TorchAPI k p := by
  constructor
  intro X Y ι u F G L d h aff B _ actor a airy m ideal ramp foot
  have := h.finite
  let := Fintype.ofFinite ι
  have bl := (WingAPI.bright (p := p) h).strict_blowup
  have hd : Dense u.stamp.ideal.good := by
    rw [u.ideal_stamp]
    have hd : Dense ((u.ideal.pull u.s).pull (proj p _)).good := bl.dense
    rw [QIdeal.good_pull] at hd
    have e := (PerfectEquiv.proj p u.S).isHomeomorph
    intro t
    obtain ⟨z, rfl⟩ := e.surjective t
    apply (isClosed_closure.preimage e.continuous).closure_subset
    exact closure_mono (Set.preimage_mono subset_closure) (hd z)

  obtain ⟨s, c, j, hs, hc, hj, es, ec, ejs, ejc⟩ := h.stages aff actor ideal hd
  have js := ejs.perfection p
  have jc := ejc.perfection p
  have sp := es.perfection p
  have cp := ec.perfection p
  have jp := jc.comp cp
  obtain ⟨D, c0, s0, j0⟩ := L.exists_show m foot airy bl
      cp.jointAction sp.jointAction jp.jointAction
      (js.joint_eqv jp sp (by rw [← Space.Hom.perfection_comp, u.ds_s, Space.Hom.perfection_comp]))
      (jc.joint_eqv jp cp rfl)
  refine ⟨D, ?_, ?_, q_approx tr actor h aff ramp D c (by rw [c0]; rfl), ?_⟩
  · rw [c0]; exact joint_approx tr actor hc cp
  · rw [s0]; exact joint_approx tr actor hs sp
  · rw [j0]; exact joint_approx tr actor hj jp

end OAI.NumberTheory.Langlands.AG.Wing
