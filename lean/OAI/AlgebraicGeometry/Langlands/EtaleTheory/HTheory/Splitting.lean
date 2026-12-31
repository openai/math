module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shears
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.Trim

/-!
# Chern characters split and add

Use a sub-line and the induced stamped subprojective bundle.
Then for additivity extract such sub-lines on flag bundles.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R : Type} [Field K] [Field R] {T : HTheory K R}
variable {X : Over (spec K)} {V : QC X.left} {m : ℕ}

lemma Basic.vanish_empty (t : T.Basic) (hx : SP X) (em : IsEmpty X.left.Pt)
    (n : ℕ) : Subsingleton (T.H X n) := by
  let f : Empty → (X ⟶ X) := fun _ => 𝟙 _
  have pieces : Pieces (Y := fun _ => X) f := ⟨fun i => i.elim, fun {i} => i.elim,isEmptyElim⟩
  exact (t.disjoint hx (fun _ => hx) pieces n).1.subsingleton

private lemma ch_eq (p : T.HasPower X V m) (d : ℕ) :
    T.ch X V m d = (d.factorial : R)⁻¹ • p.tracePow d := by
  rw [ch,dite_eq_left p]
  rfl

variable [ProjectiveFacts K] [Shears K]

lemma Basic.power (t : T.Basic) (u : T.Bundles) (hx : SP X) (v : V.HasRank m) :
    T.HasPower X V m := by
  rcases Nat.eq_zero_or_pos m with rfl|pos
  · intro n
    have := t.vanish_empty (hx.pb v) (Shears.empty v) n
    exact ⟨fun _ _ _ => funext fun s => Fin.elim0 s.i,
      fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  · exact u.hasPower hx v pos

theorem EtaleLaws.splits (t : T.EtaleLaws) (u : T.Bundles) : T.Splits := by
  intro X hx L V W h m v w d
  obtain ⟨j,s,hj,pic,hs,defn⟩ := Shears.restrict h
  have sp := hx.pb v
  have sp' := hx.pb w
  have p := t.basic.power u hx v
  have q := t.basic.power u hx w
  rw [ch_eq p, ch_eq q, ← smul_add]
  congr 1
  refine p.tracePow_trim q (T.pull j) ?_ ?_ _ ?_ d
  · intros; rw [← T.pull_comp_apply,hj]
  · erw [hyper, hyper, t.basic.pull_c sp' sp, pic]
  · intro z hz
    have eq := t.support sp.proper sp'.proper defn (Nat.add_comm _ _) z hz
    rw [hs, map_sub,map_sub,sub_eq_zero, ← t.basic.pull_c sp hx] at eq
    rw [GAlg.comm_divisor, GAlg.comm_divisor _ rfl]
    exact eq.symm

theorem Splits.adds (s : T.Splits) (t : T.Basic) (u : T.Bundles) : T.AddsCh := by
  intro X hx U V W h m n a v w d
  induction m generalizing X with
  | zero =>
    rw [zero_add] at v ⊢
    rw [ch_zero_rank,zero_add]
    exact t.ch_iso u hx v w (Shears.iso h a).some d
  | succ m ih =>
    obtain ⟨D,hD,L,A,g,ha⟩ := Shears.extract a
    have hy := hx.pb hD
    let f := pbMap X D
    obtain ⟨B,k,l,hb⟩ := Shears.rotate hy (h.pull f.left) g ha (w.pull _)
    apply (t.power u hx hD).injective m.succ_pos
    rw [map_add,t.pull_ch u hy hx _ v,t.pull_ch u hy hx _ a,t.pull_ch u hy hx _ w]
    rw [Nat.succ_add] at v ⊢
    rw [s hy k (v.pull _) hb,s hy g (a.pull _) ha,ih hy l ha hb (w.pull _),add_assoc]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
