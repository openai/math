module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Till.Counter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Money
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Bill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.SeedProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Origin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard

/-!
# Choosing and specializing one model on each branch

Use EB's presentation by cochain columns ("marks"). Make free choices
just once, on the whole branch; elsewhere take the base changed columns.
In integral cases they work (the linear system stays bijective) by
principal-direction continuation; at analytic points by EB palette lifting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Common.Hodge Module
open Function (Injective Surjective Bijective)

variable {p : Nat.Primes}

namespace Till


open Brand PowerSeries WithPiTopology EB

variable {b : Branch p} {n : ℤ}

section
variable {R S : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  {A : Seat p R} {B : Seat p S}
  {L : Roll p} {σ : R →+* S}

abbrev Roll.tracks (L : Roll p) : Tracks where
  I0 := Fin 2; I1 := L.I; I2 := L.J

namespace Mark

variable (a : Mark L A)

def score : Score A.C L.I L.J := ⟨L.eval A, columns a.y, a.good⟩

/-- A based finite free complex and a quasi-isomorphism to the Galois complex. -/
def candle : Candle L.tracks A.C where
  M := {
    C := a.score.trio
    b0 := Basis.ofEquivFun A.V.to0.symm
    b1 := Pi.basisFun _ _
    b2 := Pi.basisFun _ _
  }
  f := a.score.play
  qi := a.score.quasi

variable {a} {c : Mark L B}

omit [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S] in
lemma tuned {X Y I : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module S Y] {d : Basis I R X} {e : Basis I S Y}
    {f : X →ₛₗ[σ] Y} (h : ∀ x i, e.repr (f x) i = σ (d.repr x i)) : InTune d e f := by
  classical
  refine fun i => e.repr.injective (Finsupp.ext fun j => ?_)
  rw [h,Basis.repr_self_apply,Basis.repr_self_apply]
  split <;> simp

def Same.map (h : a.Same c σ) (f : Stem A B σ) :
    a.candle.Map c.candle f.map.live :=
  let e : a.score.Matches c.score f.map.live := ⟨fun _ => rfl, column_map f h⟩
  ⟨⟨e.map, tuned (fun _ _ => rfl), tuned (fun _ _ => rfl), tuned (fun _ _ => rfl)⟩, e.comm.symm⟩

def along (a : Mark L A) (f : Stem A B σ) (j : L.J) : B.C.X2 :=
  f.map.live.f2 (a.y j)

end Mark
end


namespace Counter

variable (d : Counter p) (b)

abbrev top := d.model b (φ := RingHom.id _) continuous_id
abbrev back := d.model b (continuous_reverse p)
abbrev aug := d.model b (continuous_constantCoeff _)
abbrev mod := d.model b (continuous_ash p)


lemma above_mod (A : Seat p (ZMod p)) : Above A := by
  intro n hn x hx
  have hx' : A.V.cochains.d (n+1 : ℕ) ((n+1 : ℕ) + 1 : ℤ) x = 0 :=
    (A.V.live_d (n+1) x).trans hx
  obtain ⟨y,h⟩ := (A.V.cochains.cls_eq_zero_iff' (n+1 : ℕ) n (by simp) x hx').mp
    ((A.V.subsingleton_H_local (n+1 : ℕ) (by omega)).allEq _ _)
  exact ⟨y,(A.V.live_d n y).symm.trans h⟩

lemma pour : Stem (d.aug b) (d.mod b) PadicInt.toZMod :=
  (d.plays _ _).stem (d.plays _ _) continuous_rz (fun _ => rfl)

lemma tip : Stem (d.top b) (d.aug b) constantCoeff :=
  (d.plays _ _).stem (d.plays _ _) (continuous_constantCoeff _) (fun _ => rfl)

lemma tilt : Stem (d.back b) (d.aug b) constantCoeff :=
  (d.plays _ _).stem (d.plays _ _) (continuous_constantCoeff _) (const_reverse p)

lemma above_aug : Above (d.aug b) := (cut_p p).above (d.pour b) (above_mod _)

attribute [local instance] Brand.compact

lemma above_top : Above (d.top b) := (cut_X p).above (d.tip b) (d.above_aug b)

lemma above_back : Above (d.back b) := (cut_X p).above (d.tilt b) (d.above_aug b)


structure Stock where
  L : Roll p
  root : Mark L (d.top b)
  center : Mark L (d.aug b)
  dust : Mark L (d.mod b)
  tip : root.Same center constantCoeff
  sift : root.Same dust (ash p)

lemma stock_exists : Nonempty (d.Stock b) := by
  obtain ⟨n,hn,_⟩ := exists_on b 0
  obtain ⟨s⟩ := seed_exists (d.int_n n)
  let L : Roll p := {
    I := s.S, J := s.J, pt := s.pt
    size := by
      rw [s.charge]
      change Fintype.card (Fin 2) + _ + _ = _
      simp
  }
  obtain ⟨dust⟩ : Nonempty (Mark L (d.mod b)) := by
    rw [mod, ← (d.plays_residue hn).eq (d.plays b (continuous_ash p))]
    exact ⟨⟨s.y,s.bij⟩⟩
  obtain ⟨center,e⟩ := (cut_p p).liftMark (d.pour b) (above_mod _) dust
  obtain ⟨root,t⟩ := (cut_X p).liftMark (d.tip b) (d.above_aug b) center
  refine ⟨⟨L,root,center,dust,t,?_⟩⟩
  intro j x i; rw [ash, RingHom.comp_apply,t,e]


namespace Stock

variable {d b} (s : d.Stock b)

section
variable {R S : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  {A : Seat p R} {B : Seat p S} {φ : Λ p →+* R} {ψ : Λ p →+* S}

/-- Compatible specialization. -/
structure Ray (a : Mark s.L A) (φ : Λ p →+* R) : Prop where
  cont : Continuous φ
  plays : d.Plays b A φ
  eq : s.root.Same a φ

variable {s} {a : Mark s.L A} {c : Mark s.L B} {σ : R →+* S}

def Ray.map (u : s.Ray a φ) (v : s.Ray c ψ) (k : Continuous σ) (e : ∀ x, σ (φ x) = ψ x) :
    a.candle.Map c.candle (u.plays.stem v.plays k e).map.live :=
  Mark.Same.map (by intro j x i; rw [← u.eq,e,v.eq]) _

end

lemma ray_root : s.Ray s.root (RingHom.id _) :=
  ⟨continuous_id,d.plays _ _,fun _ _ _ => rfl⟩

lemma ray_center : s.Ray s.center constantCoeff :=
  ⟨continuous_constantCoeff _,d.plays _ _,s.tip⟩

lemma ray_dust : s.Ray s.dust (ash p) :=
  ⟨continuous_ash p,d.plays _ _,s.sift⟩


def mirror : Mark s.L (d.back b) where
  y := s.root.along (s.ray_root.plays.stem (d.plays _ _) (continuous_reverse p) (fun _ => rfl))
  good := (cut_X p).works (d.tilt b) (by
    intro j x i
    exact (const_reverse p _).trans (s.tip j x i)) s.center.good

lemma ray_mirror : s.Ray s.mirror (reverse p) :=
  ⟨continuous_reverse p,d.plays _ _,fun _ _ _ => rfl⟩

/-- Integral specialization, e.g. to the lattice at any integral weight
(use `weight_ash` and `weight_matrix`). -/
lemma integral {A : Seat p ℤ_[p]} {φ : Λ p →+* ℤ_[p]} (t : d.Plays b A φ)
    (k : Continuous φ) (e : ∀ x, PadicInt.toZMod (φ x) = ash p x) :
    Above A ∧ ∃ a : Mark s.L A, s.Ray a φ := by
  have f := t.stem s.ray_dust.plays continuous_rz e
  let y := s.root.along (s.ray_root.plays.stem t k (fun _ => rfl))
  exact ⟨(cut_p p).above f (above_mod _),
    ⟨y,(cut_p p).works f (fun j x i => (e _).trans (s.sift j x i)) s.dust.good⟩,
    k,t,fun _ _ _ => rfl⟩


variable (hn : On b n)

/-! ### Recognizing analytic specializations -/

include hn in
lemma exists_residue : ∃ a : Mark s.L (d.residue n), s.Ray a (ash p) := by
  rw [(d.plays_residue hn).eq s.ray_dust.plays]
  exact ⟨_,s.ray_dust⟩

@[reducible] def seed (hn : On b n) : Seed (d.int_n n) where
  S := s.L.I
  J := s.L.J
  pt := s.L.pt
  y := (s.exists_residue hn).choose.y
  bij := (s.exists_residue hn).choose.good
  charge := by
    rw [s.L.size]
    change _ = Fintype.card (Fin 2) + _ + _
    simp
  vanish := above_mod (d.residue n) 2 le_rfl

lemma seed_y (j x i) : ash p ((s.root.y j).val x i) = ((s.seed hn).y j).val x i :=
  (s.exists_residue hn).choose_spec.eq ..

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R]
  {w : R} (h : ‖w‖ < 1)


def model : Model (s.seed hn) h where
  θ := max (tiny p) ‖w‖
  lo := le_max_of_le_left (by rw [tiny,Padic.norm_p])
  w_le := le_max_right ..
  lt := max_lt (tiny_lt p) h
  y := s.root.along (B := d.et n h) (s.ray_root.plays.stem (d.plays_et hn h)
    (continuous_tune ..) (fun _ => rfl))
  near j := by
    refine boundC (le_max_of_le_right (norm_nonneg _)) (fun x i => ?_)
    change ‖tune p n h ((s.root.y j).1 x i) - (((s.seed hn).y j).1 x i).val‖ ≤ _
    rw [← map_natCast (tune p n h), ← map_sub]
    apply tune_small
    change ash p _ = 0
    rw [map_sub, map_natCast,s.seed_y hn,ZMod.natCast_zmod_val,sub_self]

def light (hn : On b n) (h : ‖w‖ < 1) : Mark s.L (d.et n h) where
  y := (s.model hn h).y
  good := (s.model hn h).score.bij

lemma ray_light : s.Ray (s.light hn h) (tune p n h) :=
  ⟨continuous_tune ..,d.plays_et hn h,fun _ _ _ => rfl⟩


def wire : Wire d.V b where
  I := s.L.tracks
  light n hn _ h := (s.light hn h).candle
  burn := by
    intro R S _ _ _ _ _ _ _ _ _ _ n m w w' hw hw' hn hm σ hs f hf
    have u := s.ray_light hn hw
    have v := s.ray_light hm hw'
    have k : Continuous σ.toRingHom := σ.cont
    have e x : σ.toRingHom (tune p n hw x) = tune p m hw' x :=
      power_ext (f := _root_.RingHom.comp ..)
        (k.comp (continuous_tune p n hw)) (continuous_tune p m hw')
        (by rw [RingHom.comp_apply,tune_X,tune_X]; exact hs) x
    obtain rfl : f = (u.plays.stem v.plays k e).map :=
      CRep.SHom.ext (fun _ => funext (hf _))
    exact ⟨u.map v k e⟩


end Stock

abbrev rational (n : ℤ) := d.et n (zeroBound p)

abbrev frame {n : ℤ} (x : (d.V.atT n).Frame) :
    Basis (Fin 2) ℚ_[p] (d.rational n).C.H1 :=
  x.map (d.V.atT n).c.etHere

namespace Stock

variable {d b} (s : d.Stock b) (hn : On b n)

abbrev stamp (hn : On b n) : Mark s.L (d.rational n) :=
  s.light hn (zeroBound p)

lemma ray_stamp : s.Ray (s.stamp hn) (ev p n) :=
  RingHom.ext (tune_ev p n) ▸ s.ray_light hn (zeroBound p)

include s hn in
lemma pure (x : (d.V.atT n).Frame) : (d.rational n).C.Pure :=
  (s.model hn (zeroBound p)).pure_of_card (d.frame x) rfl

lemma cost_stamp (x : (d.V.atT n).Frame) :
    cost (s.stamp hn).candle (d.frame x) = s.wire.origin n hn x := rfl

lemma calibrate {L : d.V.V.ZLattice p} (h : d.V.c.Mates L)
    (x : (d.V.atT n).Frame) :
    pitch p (s.wire.origin n hn x) = ((L.tateTwist n).tau x : ℝ) := by
  rw [← s.cost_stamp hn, pricing_price _ _ (s.pure hn x)]
  have t : (d.V.atT n).c.Mates (L.tateTwist n) := h
  exact origin (s.model hn (zeroBound p)) t (s.pure hn x) x

end Stock
end Counter

end Till
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
