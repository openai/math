module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Whisker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Away-sector operations on unary words

After whiskering, lift values by splicing out and back. On any
chosen pin duration, the extra cost, supported at p, is invertible.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory Limits

private lemma of_iso {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {d e : T} {p : Cut T} {F G : T ⥤ C} {f : Sat F G d}
    (h : ∀ t, IsIso (QSlot.inc G p t))
    (hle : d ≤ e + p) :
    ∃ g : Sat F G e, g.Refines f p := by
  refine Sat.refines_of_vanish (fun _ => by infer_instance) hle ?_
  have : IsIso (QSlot.increase G p) := (NatTrans.isIso_iff_isIso_app _).mpr h
  have z : QSlot.π G [p] = 0 := by
    rw [← cancel_epi (QSlot.increase G p), (QSlot.exact_π ..).zero, comp_zero]
  rw [Sat.qslot_eq_zero_iff,z]
  simp

variable {p : Nat.Primes} {I : Type} {i : I} {v : Place ℚ} {x y : Wrd I}

namespace Sense
variable {R : Realization} [R.World] [Finite I] [LinearOrder I] (S : Sense R p I)

lemma displayX_paid
    (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) (bg : Option (Wrd I))
    (M : Matrix y.ι x.ι (ZMod (p.val ^ S.n))) :
    ∃ r : Cut ℝ, ∃ f : Sat (S.X (x.onRight bg)) (S.X (y.onRight bg))
        (STw.ordPin p i (WKey.duration (.finite (ratPlace p)) r)).val,
      S.DisplayX f (WW.rightMat x y bg M) := by
  obtain ⟨m,hm⟩ := (S.unary_basis _ _ hx).clear
  obtain ⟨n,hn⟩ := (S.unary_basis _ _ hy).inv.clear
  let z : NNReal := ↑(m+n)
  let r : Cut ℝ := ⟨z * Phase.period p,mul_nonneg z.coe_nonneg (Phase.period_pos p).le⟩
  let D := WKey.duration (.finite (ratPlace p)) r
  let c := STw.ordPin p i D
  have le : (S.net.cost (Pi.single i m)).val + (S.net.cost (Pi.single i n)).val ≤ c.val := by
    change ((S.net.cost (Pi.single i m)) + S.net.cost (Pi.single i n)).val ≤ _
    rw [Patch.Net.cost_single,Patch.Net.cost_single,← add_nsmul,nsmul_net_c]
    have := STw.exp_le_ofTT p i z
    rw [STw.ofTT_unary] at this
    exact this
  obtain ⟨f,hf⟩ := S.display_rightMat (ps := []) bg M
    (fun k => ⟨_,(S.displayX_addOn_out x bg _ hm k).qslot⟩)
    (fun k => ⟨_,(S.displayX_addOn_back y bg _ hn k).qslot⟩) le c.2
  exact ⟨r,f,displayX_iff.mpr hf⟩

lemma display_port (hne : v ≠ .finite (ratPlace p)) (t : Cut ℝ)
    (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) (bg : Option (Wrd I))
    {d : STw p I} (hd : 0 ≤ d) (M : Matrix y.ι x.ι (ZMod (p.val ^ S.n))) :
    ∃ f : Sat (S.slot (x.onRight bg) ((port i v t).scuts p))
        (S.slot (y.onRight bg) ((port i v t).scuts p)) d,
      S.Display f (WW.rightMat x y bg M) := by
  obtain ⟨r,f,hf⟩ := S.displayX_paid hx hy bg M
  let D := WKey.duration (.finite (ratPlace p)) r
  have ap : apart (WKey.duration v t).val D.val :=
    RefinesPole.apart_pinCut Pole hne t r
  have hi := S.iso_inc_of_acyclic (y.onRight bg)
    (S.acyclic_ordPin_pair (y.onRight bg) i ap) (S.killed (List.mem_singleton_self _))
  obtain ⟨g,hg⟩ := of_iso (f := f.qslot ((port i v t).scuts p)) hi (le_add_of_nonneg_left hd)
  exact ⟨g,hf.qslot.of_refines (STw.Fog.pin ..) hg⟩

lemma robust_pin {a : WAtom x y} {s : Cut ℝ}
    (h : a.WFAt p) (k : a.key = .pin i v s) (hd : 0 ≤ a.cost)
    (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) :
    a.Robust S := by
  apply WAtom.robust_of_right h
  intro w
  refine ready_port (h.right w) k (fun t g => ?_)
  rw [WAtom.testMat_right]
  have hv : v ≠ .finite (ratPlace p) := by simpa [k] using h.key
  exact S.display_port hv t hx hy (some w) (map_nonneg (STw.ofTT p) hd) _

end Sense

namespace WOp.Impl

lemma pin_availAt {a : WAtom x y} {s}
    (h : a.WFAt p) (k : a.key = .pin i v s) (hd : 0 ≤ a.cost)
    (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) :
    (atom a).AvailAt p where
  wfAt := h
  all S σ hs := by
    let e := Function.Embedding.mk σ hs
    refine S.robust_pin (h.reaxis hs) (i := σ i) (v := v) (s := s) (by simp [k])
      ?_ ?_ ?_
    · change 0 ≤ (a.reaxis e).cost
      rw [WAtom.cost_reaxis]
      exact map_nonneg (LegTwist.extendHom e) hd
    · simpa [WW.axes_reaxis] using Set.image_mono (f := σ) hx
    · simpa [WW.axes_reaxis] using Set.image_mono (f := σ) hy

end WOp.Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
