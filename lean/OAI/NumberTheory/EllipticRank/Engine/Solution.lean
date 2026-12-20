module
public import OAI.NumberTheory.EllipticRank.Engine.Toll
public import OAI.NumberTheory.EllipticRank.Engine.Action

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

namespace Market

variable {E F : Card B a} {r : Sensor a}
variable {i : Socket s} {u : Op s}

/-- Shear in a solution; the mixed locked guard now adds no more cost (up to `o`-vanishing) than
the bare guard-plus-output on the fresh socket. -/
theorem toll_free (fresh : E.On i.rangeᶜ) (a : M.Action i.rangeᶜ u)
    (p : M.Knows o E.g (u ▷ F.g))
    (e : M.Knows o E.g {see r 0 (u ⋆ₑ F.x - E.x)}) :
    o.Vanish (M.toll r E F) := by
  have hr := e.sense
  let q := (F.into i).lock r E.x
  have ok : B.Ok q := (F.into i).ok_lock hr E.good
  let t := E.g ⊔ (F.into i).full r
  have ht : B.Ok t := E.ok.sup ((F.into i).ok_full hr)
  have k : M.Knows o t (tilt i u ▷ (E.g ⊔ q)) := by
    have rfl' := Knows.refl (M := M) (o := o) ht
    rw [Op.load_sup,fresh.1.tilt]
    apply rfl'.fst.both
    unfold q Card.lock
    rw [Op.load_sup,Op.load_only,Op.run_see,Op.act_sub,fresh.2.tilt]
    change M.Knows o t (tilt i u ▷ plug i ▷ F.g ⊔
      {see r 0 (tilt i u ⋆ₑ plug i ⋆ₑ F.x - E.x)})
    rw [← Op.mul_load,← Op.mul_act,tilt_plug,Op.add_act,add_sub_assoc]
    have priv : M.Knows o t (plug i ▷ F.g) := rfl'.snd.fst
    exact (priv.load_add (p.up ht le_sup_left) F.ok (.plug i) a.stable).both
      (rfl'.snd.snd.add (e.up ht le_sup_left))
  have width : M.cost t = M.cost E.g + M.cost (F.full r) := by
    unfold t
    rw [M.separate E.ok ((F.into i).ok_full hr) fresh.1 (by
      rw [compl_compl_region]; exact (F.on_into i).full r),M.full_into hr]
  have l := M.mono (k.left.sup k.right) le_sup_right
  rw [a.iso (fun _ => id) (E.ok.sup ok)] at l
  have fee : M.toll r E F = M.cost (E.g ⊔ q) - M.cost t := by
    rw [M.toll_at hr _ _ fresh,width]
    unfold delta q; ring
  rtrop only [M.toll_nonneg hr E F,fee,l,k.approx]
