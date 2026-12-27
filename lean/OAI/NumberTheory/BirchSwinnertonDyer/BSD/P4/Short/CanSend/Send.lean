module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Courier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.CanSend
open P2 Common SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable {α I : Type} {u : α → ℝ}

private lemma sign_ok (a : Letter) {x y : I} (hne : x ≠ y) {c : ℝ}
    (e : Cut Seam) (p : Pole)
    (hf : if a.neg then Forward e c c else Forward e.val.transpose c c)
    (hp : Pays a.prim e true p) :
    let f := WOp.tranSign a y x c c (revCut e) false p
    f.Single (.edge x y e) ∧ f.Avail := by
  constructor
  · cases a with
    | mk A neg =>
      cases neg
      · rw [← Letter.plus]; simp [WOp.Single, WOp.keys_tranSign_plus]
      · rw [← Letter.minus]; simp [WOp.Single, WOp.keys_tranSign_minus]
  · refine WOp.tranSign_avail hne.symm ?_ hp.transpose
    change a.Forward e.val.transpose c c
    simpa only [Letter.Forward, Seam.transpose_transpose]

lemma ins (a : Letter) {c : α → ℝ} (hc : Lin u c) :
    CanSend u (fun _ => a.neg) (fun i => Wrd.ins a () (c i)) := by
  intro t ht
  filter_upwards [tiny.postage u a.prim ht, tiny.le (UnitScale.exp hc)]
  rintro ε hp hc E rfl hf I o
  obtain ⟨p,hp₀,ha,hm,hp⟩ := hp E rfl hf.green
  let e (i : α) : Cut Seam := ⟨E.s i,E.nonneg i⟩
  have avail i := sign_ok a o.ne (e i) (p i) (hf.forward i (hc i)) (hp i)
  exact ⟨{
    green := hf.green
    p := p
    nonneg := hp₀
    apart := ha
    fly i := WOp.tranSign a o.y o.x (c i) (c i) (revCut (e i)) false (p i)
    single i := (avail i).1
    avail i := (avail i).2
    cost i := WOp.cost_tranSign ..
    mat i _ _ := WOp.mat_tranSign ..
  }, hm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.CanSend
