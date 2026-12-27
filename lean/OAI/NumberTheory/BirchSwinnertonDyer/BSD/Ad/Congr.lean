module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Algebra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Gate congruence (eventually at the thermal UF)

An operator eventually zero carries between any two clouds.
Therefore gates eventually equal act equally on the stabilized space.
The criterion `FreeArrow` permits wider applicability too.
-/

open H.Row H2 CAT _root_.Filter Filter Topology

variable {e : Env} {S : World} {A B C : Slot} [Live A] [Live B] [Live C]

/-- An operator carrying between all clouds. -/
def FreeArrow (e : Env) (f : Op B A) : Prop :=
  ∀ (X : Cloud e A) (Y : Cloud e B), X.Carry f Y

namespace FreeArrow

open Cloud

variable {f : Op B A}

theorem of_shift {a : Cloud e A} {b : Cloud e B}
    (h : ∀ t, a.Carry f (shift t b)) : FreeArrow e f := by
  intro X Y
  have g := (h 0).admits
  suffices X ≤ X.cut f Y from ((le_cut g).mp this).2
  apply le_of_tendsto' (near a X).tendsto_inf
  intro t
  refine (le_cut g).mpr ⟨inf_le_left, ?_⟩
  suffices (X ⊓ shift t a).extend f Y ≤ Y from ((extend_le g).mp this).1
  apply ge_of_tendsto' (near b Y).tendsto_sup
  intro s
  have hs := (h (-t + -s)).shift t
  rw [shift_shift, add_neg_cancel_left] at hs
  exact (extend_le g).mpr ⟨hs.mono inf_le_right le_sup_right, le_sup_left⟩

theorem of_cost (p : e.Peers A B) (h : ∀ t, e.Cost f t) : FreeArrow e f :=
  of_shift fun t => Carry.cost p (h t)

theorem of_eventually (p : e.Peers A B) (h : ∀ᶠ i in e.u, f i = 0) :
    FreeArrow e f :=
  of_cost p fun _ t _ => h.mono fun i hi => by
    dsimp only
    rw [hi, Matrix.opNorm_zero]
    exact (e.budget_pos t i).le

theorem kron_one (h : FreeArrow e f) :
    FreeArrow e (f ⍟ (1 : Op C C)) := by
  apply of_shift (a:=0) (b:=0)
  intro t
  simpa using (h 0 (shift t 0)).kron (Carry.one (X:=(0 : Cloud e C)))

theorem neg (h : FreeArrow e f) : FreeArrow e (-f) := by
  apply of_shift (a:=0) (b:=0)
  intro t
  have hm : (0 : Cloud e A).Carry (-1 : Op A A) 0 := by
    simpa using Carry.cost (e:=e) (A:=A) .refl (.neg .one)
  simpa using hm.mm (h 0 (shift t 0))

theorem carry_iff {f' : Op B A} (h : FreeArrow e (f - f'))
    (X : Cloud e A) (Y : Cloud e B) :
    X.Carry f Y ↔ X.Carry f' Y := by
  constructor
  · intro hX
    simpa using (h.neg X Y).add hX
  · intro hX
    simpa using (h X Y).add hX

end FreeArrow

theorem Cloud.act_eq_of_free {g h : BasisChange B A}
    (hg : e.Ready g) (hh : e.Ready h) (hf : FreeArrow e (g.mat - h.mat))
    (X : Cloud e A) : X.act g = X.act h := by
  apply eq_of_forall_ge_iff
  intro Y
  rw [← carry_act_iff hg, ← carry_act_iff hh, hf.carry_iff]

theorem Core.act_eq_of_free {g h : Gate e A B}
    (hf : FreeArrow e (g.mat - h.mat)) (x : Core e A) : x.act g = x.act h := by
  rw [act, act, Cloud.act_eq_of_free g.ready h.ready hf]

namespace World.Space

theorem act_eq_of_free {g h : ℕ → Gate S.e A B}
    (hf : ∀ᶠ n in deep, FreeArrow S.e ((g n).mat - (h n).mat))
    (x : S.Space A) : x.act g = x.act h := by
  obtain ⟨w,a,ha⟩ := x.represented
  refine (ha.act g).uniq ((ha.act h).congr ?_)
  refine hf.mono fun n hn => Eq.symm (Core.act_eq_of_free ?_ _)
  simpa only [Gate.mat_kron, Gate.mat_refl, Mat.sub_kron] using hn.kron_one (C:=w.slot n)

theorem act_eventually {g h : ℕ → Gate S.e A B}
    (hf : ∀ᶠ n in deep, ∀ᶠ i in S.e.u, (g n).mat i = (h n).mat i)
    (x : S.Space A) : x.act g = x.act h :=
  act_eq_of_free (hf.mono fun n hn =>
    .of_eventually (g n).ready.admits.peers (hn.mono fun _ hi => by
      rw [Mat.sub_apply, hi, sub_self])) x

theorem perm_congr {r s : Reindex A B}
    (h : ∀ᶠ i in S.e.u, r i = s i) (x : S.Space A) : r ◂ₛ x = s ◂ₛ x := by
  apply act_eventually
  refine Eventually.of_forall fun _ => h.mono fun i hi => ?_
  ext
  simp only [Gate.mat_perm, Reindex.mat_apply]
  rw [hi]

end World.Space

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
