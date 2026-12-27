module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Seats.Pendant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Blend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Fee

/-!
# Shifted presentation in a seat
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
namespace BSD.P3.Raw.Cabin.Seats
open P4 Etui Pin P2 Sound WX Rect Backdrop

variable {C : Context} {b : Cabin C} {a : C.Coast}
variable (e : b.Seats a) (Y : Primary) (I : Slab) (c : ℝ) (p : Nat.Primes)

open LegTwist

private abbrev l :=
  legBand Y.height (e.legAnchor Y I).light (b.dock a.val.uniform) I

private abbrev m (d : ℝ) :=
  (e.covers.lays (Y.pitch c)).wireBox.mark (b.plc0 (.finite p)) (b.dp0 d - b.dp0 0)

open P4.Wide

lemma zero_cap {p : Nat.Primes} {t : Ceiling} (h : t (.finite p) = 0) :
    t (.finite p) = -0 := h.trans (neg_zero.symm)

lemma nonpos_cap {p : Nat.Primes} {t : Ceiling} (h : t (.finite p) = 0) :
    0 ≤ -(t (.finite p)) := by rw [h,neg_zero]

abbrev Sample (t : Ceiling) (d : ℝ) :=
  Spool (((nominal C).wide Y a.val c).E t)
    ((((nominal C).wide Y a.val c).band (.finite p)).B 0 d)
    ((nominal C).legging Y a.val I c t).raw

lemma tall (d : ℝ) :
    ∀ᶠ t in comap deg atTop, ∀ (z : t (.finite p) = 0)
      (h : ((nominal C).wide Y a.val c).High t),
      ∃ s : Sample (a:=a) Y I c p t d,
        s.stamp ≫ s.leg = (nominal C).legRes Y a.val I c t ∧
        s.stamp ≫ s.band =
          ((nominal C).wide Y a.val c).read (.finite p) d h (nonpos_cap z) ∧
        Nonempty (Show (e.legAlbum Y I c p t)
          (e.covers.albumR (Y.pitch c) p d (zero_cap z)) s) := by
  have hi (d : b.W.Depth) : ∀ᶠ t in comap deg atTop, d ≤ (b.cap0 t).deg := by
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (d ()))] with t ht
    exact fun | () => ht
  filter_upwards [Pose.Lays.deep (l:=l e Y I) (m:=m e Y c p d)
    hi (e.covers.lays (Y.pitch c)) (live_oneLeg ..) (live_unary ..)]
    with t D z h
  obtain ⟨s,g,u,k⟩ := stage (e.covers.albumE (Y.pitch c) p h)
    (e.covers.albumR (Y.pitch c) p d (zero_cap z)) (e.legAlbum Y I c p t)
    D (single _ (l e Y I)).snd (single _ (m e Y c p d)).snd rfl rfl
  refine ⟨s,g.trans ?_,u.trans ?_,k⟩
  · have v := e.covers.cladE (Y.pitch c) p h
    have x := e.clad Y I c p t
    rw [v.eq,x.eq]
    exact v.sees.send_res x.sees _
  · exact (e.covers.lays (Y.pitch c)).peer_read_mark _ _ le_rfl (b.get0 (zero_cap z))
      (fun _ => nonpos_cap z) () h

end BSD.P3.Raw.Cabin.Seats

end OAI.NumberTheory.BirchSwinnertonDyer
