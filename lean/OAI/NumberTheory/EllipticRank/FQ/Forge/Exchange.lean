module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Slide

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

namespace Firing
variable {z : Input} {x : Bed z} {ω : Oracle.Eye} {v : Mode z}
variable {p q r : Firing x}

instance : Zero (Firing x) := ⟨★(0)⟩

theorem ok_zero (a : x.Ready) : Ok ω v (0 : Firing x) := by
  refine ⟨a, fun j k => ?_⟩
  rw [show (0 : Firing x).send v j = 0 from by standardize; rfl]
  exact Link.sink_zero a (mirror_fuel ω v k).ready

@[internal] def tern (p q r : Firing x) : Firing x := ★(p-q+r)

theorem tern_le {g} (hg : (stock z).Ok g)
    (hp : p.Ok ω v) (hq : q.Ok ω v) (hr : r.Ok ω v) :
    ((p.tern q r).panel v g).price ω ≤ charge ω v g := by
  have a := free_back ω v hg
  obtain ⟨f,hf,s⟩ := a.lifts p hp
  obtain ⟨d,hd,t⟩ := a.lifts q hq
  obtain ⟨e,he,u⟩ := a.lifts r hr
  have h : Agree (root g) ((back v g).pre (f.tern d e)) (p.tern q r) := by
    standardize with s t u
    intro j m; simp only [Pi.add_apply,Pi.sub_apply]
    rw [← s j m, ← t j m, ← u j m]
    simp [Assign.pre,AddMonoidHom.comp_add,AddMonoidHom.comp_sub]
  rw [← panel_agree v h le_rfl,panel_pre]
  exact Song.tern ω hf hd he a.mirror (good_panel _ v a.ok.1 hg)

/-- On socket `f` copy assignment from socket `i` (delay `d`); off `f` zero. -/
@[internal] def cross (p : Firing x) (f i : Socket (abc z)) (d : ℝˢ) : Firing x :=
  ★((p.inner i d).outer f 0)

variable (f i : Socket (abc z)) {d : ℝˢ}

theorem Ok.cross (hp : p.Ok ω v) (md : z.G.Mod d) (l : 0 ≤ d) :
    (p.cross f i d).Ok ω v := by
  refine ⟨hp.1,fun j k => ?_⟩
  by_cases h : j.store ∈ f.range
  · obtain ⟨j,rfl⟩ : ∃ u : Key (abc z), u.rename f 0 = j := by
      standardize with h; exact Alphabet.Key.mem_range _ _ _ h
    have t := ((stock z).openKey_rename f z.G.mod_zero j).mp k
    have s := hp.2 _ (((stock z).openKey_rename i md j).mpr t)
    refine like s hp.1 (mirror_fuel ω v k).ready (by standardize; rfl) ?_ ?_
    · standardize; rw [Assign.outer_rename]; exact ⟨_,.refl _,fun _ _ => .rfl⟩
    · standardize with l; intro h P
      rw [dawn_rename,map_zero,Test.shift_zero,Assign.outer_rename]
      apply le_trans _ (h P)
      rw [dawn_rename]
      exact Test.pull_mono (Test.le_shift _ (δ_nn _ l)) _
  · rw [show (p.cross f i d).send v j = 0 from by standardize with h; simp [Assign.outer,h]]
    exact Link.sink_zero hp.1 (mirror_fuel ω v k).ready

variable (ω v)

theorem ok_plus {g} (hg : (stock z).Ok g) (md : z.G.Mod d) :
    (stock z).Ok ((1 + post i d * peek f) ▷ g) :=
  hg.load _ fun _ _ h => by
    rw [Op.add_act,Op.one_act,Op.mul_act]
    exact h.add ((h.peek _).post _ md)

theorem shear_plus {g} (hg : (stock z).Ok g) (md : z.G.Mod d) (l : 0 ≤ d) :
    charge ω v ((1 + post i d * peek f) ▷ g) ≤ charge ω v g := by
  have h := ok_plus f i hg md
  have hp := (free_back ω v h).ok
  have hq := hp.cross f i md l
  refine le_trans ?_ (tern_le hg hp (ok_zero hp.1) hq)
  refine le_of_eq (price_eq ω (good_panel _ _ hp.1 h) (good_panel _ _ hp.1 hg) ?_)
  standardize
  apply Assign.panel_load
  intros; simp

theorem ok_minus {g} (hg : (stock z).Ok g) (md : z.G.Mod d) :
    (stock z).Ok ((1 - post i d * peek f) ▷ g) :=
  hg.load _ fun _ _ h => by
    rw [Op.sub_act,Op.one_act,Op.mul_act]
    exact h.sub ((h.peek _).post _ md)

theorem shear_minus {g} (hg : (stock z).Ok g) (md : z.G.Mod d) (l : 0 ≤ d) :
    charge ω v ((1 - post i d * peek f) ▷ g) ≤ charge ω v g := by
  have h := ok_minus f i hg md
  have hp := (free_back ω v h).ok
  have hq := hp.cross f i md l
  refine le_trans ?_ (tern_le hg hp hq (ok_zero hp.1))
  refine le_of_eq (price_eq ω (good_panel _ _ hp.1 h) (good_panel _ _ hp.1 hg) ?_)
  standardize
  apply Assign.panel_load
  intros; simp
