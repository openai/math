module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Till.Bell.Accord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Till.Punch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Music.Beat.Pair

/-!
# Pairing unit

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
open Common Common.Hodge Module
open Function (Injective Surjective Bijective)

variable {p : Nat.Primes}

namespace Till


open Brand PowerSeries WithPiTopology

variable {b : Branch p} {n : ℤ}

lemma Roll.balanced (L : Roll p) : L.tracks.Balanced (Fin 2) :=
  ⟨Fintype.equivOfCardEq (by simp [Tracks.Center,tracks,L.size])⟩

namespace Stake

variable (u : Stake p) (s : u.d.Stock b) (t : u.d.Stock (-b))

def beat := (Bell.whole p).beat (u.whole b).pair s.root.candle t.mirror.candle

section
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  {A B : Seat p R} {φ ψ : Λ p →+* R}
  (k : Bell p R)
  {x : Mark s.L A} {y : Mark t.L B}

lemma reaches
    (a : s.Ray x φ) (c : t.Ray y ψ) (e : ∀ v, φ (reverse p v) = ψ v) :
    (u.beat s t).Specializes
      (k.beat (u.plays k a.plays c.plays a.cont e).pair x.candle y.candle)
      (s.ray_root.map a a.cont (fun _ => rfl)).sp
      (t.ray_mirror.map c a.cont e).sp :=
  (Bell.whole p).beat_specializes _ _ _ _ _ a.cont (u.form_cast _ k a.cont) _ _

end

lemma coin_exists : ∃ v : (Λ p)ˣ, (u.beat s t).Intrinsic (Fin 2) v := by
  have h := u.reaches s t (Bell.red p) s.ray_dust t.ray_dust (ash_reverse p)
  have hs : Surjective (ash p) := fun x =>
    ⟨x.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  refine Music.Beat.unit hs (fun x hx => ash_local p x hx.isUnit)
    h ((Bell.red p).perfect _ _ _ ?_) _
  exact LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (u.unit (Bell.red p)).ne_zero

def coin := (u.coin_exists s t).choose

lemma minted : (u.beat s t).Intrinsic (Fin 2) (u.coin s t) :=
  (u.coin_exists s t).choose_spec

def centerBeat := (Bell.int p).beat
  (u.plays _ s.ray_center.plays t.ray_center.plays s.ray_center.cont (const_reverse p)).pair
  s.center.candle t.center.candle

lemma coin_center : (u.centerBeat s t).Intrinsic (Fin 2)
    (constantCoeff (u.coin s t : Λ p)) :=
  (u.reaches s t _ s.ray_center t.ray_center (const_reverse p)).intrinsic (u.minted s t)

open scoped Classical in
lemma center_unique (w : ℤ_[p]) (h : (u.centerBeat s t).Intrinsic (Fin 2) w) :
    constantCoeff (u.coin s t : Λ p) = w :=
  (u.coin_center s t s.L.balanced t.L.balanced).unique (h _ _)


def dial (hn : On b n) (x : (u.d.V.atT n).Frame) :=
  (u.d.frame x).map (s.stamp hn).candle.pass.h1.symm

lemma dial_eq (hn : On b n) (x : (u.d.V.atT n).Frame) (i) :
    Bell.cup1 _ (u.dial s hn x i) = (u.changeRep n).H1 (x i) := by
  rw [dial,Basis.map_apply,Bell.cup1,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,Counter.frame,Basis.map_apply]
  exact (u.d.V.atT n).c.live_etHere _

open _root_.CategoryTheory CategoryTheory

lemma backTrace (n) (x y) :
    (Bell.rat p).trace ((u.rational n).pair.cup ((u.changeRep n).H1 x)
      ((u.changeRep (-n)).H1 y)) =
    tateQ.inv p (ratPlace p).prolong.toRingHom ((u.P.pair n).cup x y) := by
  have h := (u.P.pair n).cup_map (u.rational n).pair _ _ (𝟙 _) (u.change_form n) x y
  erw [h,CRep.Hom.H_id]
  exact Bell.trace_rat _


lemma duality (hn : On b n)
    (x : (u.d.V.atT n).Frame) (y : (u.d.V.atT (-n)).Frame) :
    ev p n (u.coin s t) * s.wire.origin n hn x *
      t.wire.origin (-n) hn.negative y =
    (Matrix.of fun i j =>
      tateQ.inv p (ratPlace p).prolong.toRingHom ((u.P.pair n).cup (x i) (y j))).det := by
  have h := u.reaches s t (Bell.rat p) (s.ray_stamp hn)
    (t.ray_stamp hn.negative) (ev_reverse p n)
  refine ((u.minted s t).measures _ _ _ h
    ((s.stamp hn).candle.pure (s.pure hn x))
    ((t.stamp hn.negative).candle.pure (t.pure hn.negative y))
    (u.dial s hn x) (u.dial t hn.negative y)).trans ?_
  apply congrArg; ext i j
  rw [Matrix.of_apply,Matrix.of_apply,Bell.beat_h1,dial_eq,dial_eq]
  exact u.backTrace ..


end Stake

namespace Counter

variable (d : Counter p)

def pack (s : ∀ b, d.Stock b) : Accounts d.V where
  wire b := (s b).wire
  calibrate _ h b _ hn x := (s b).calibrate hn h x
  coin P b := (Stake.mk d P).coin (s b) (s (-b))
  duality P b _ hn x y := (Stake.mk d P).duality (s b) (s (-b)) hn x y

def accounts : Accounts d.V :=
  d.pack (fun b => Classical.choice (d.stock_exists b))

end Counter

end Till
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
