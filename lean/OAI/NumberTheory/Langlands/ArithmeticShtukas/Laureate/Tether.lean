module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Kite
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cord

/-!
# Unit kite
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)


variable (i : DyeIndex) (v : z.Y F L) {m : S.Move}

lemma beach_pass (f : Mor X Y) (m : S.Move) (c : Cover g X X') (d : Cover g Y Y') :
    pressIn m (beach p i c d ((rainbow p).F.map f)) = c.pass d (x.Ws.F.map f) := by
  unfold pressIn beach Cover.pass Ferry.haul Gate.map
  erw [← Ferry.ride_move]
  erw [(port p i).fuse.passive, (pegleg g).fuse.passive]
  erw [Stored.move_passive]; rfl


abbrev tether (A : Dock z F L) (v : z.Y F L) (μ n : S.Move) :
    Throw (rainbow p) Unit A.cell :=
  ⟨fun _ => v, fun _ => id, fun _ => (expand p n).map, fun _ X => trail (Luff.cord A v μ X)⟩


variable [Db.Law] [S.Pulls] [U.CI] [V.CI] [WakeLaw]
variable [Probe.PricingAPI] [PrismLaw] [InkLaw] [PIT.Rollout.Tools]


variable (hm : Snug L m)
include hm

lemma lake_band (f : Mor X Y) :
    lake p W m i v ((rainbow p).F.map f) = η.h.map (A.band v f) := by
  obtain ⟨_,⟨c⟩⟩ := H.k.exists_cover X
  obtain ⟨_,⟨d⟩⟩ := H.k.exists_cover Y
  refine (beaches p W i v hm ((rainbow p).F.map f) c d).symm.unique (Across.symm ?_)
  have := W.iso v c
  have := W.iso v d
  unfold surf
  rw [beach_pass, trail_eq, trail_eq, across]
  exact W.parcel v c d (Stored.supports_passive ..)

lemma lake_seq (f : (rainbow p).arr X Y) (g : (rainbow p).arr Y Z) :
    lake p W m i v (f ≫ₐ g) = lake p W m i v f ≫ lake p W m i v g := by
  obtain ⟨_,⟨c⟩⟩ := H.k.exists_cover X
  obtain ⟨_,⟨d⟩⟩ := H.k.exists_cover Y
  obtain ⟨_,⟨e⟩⟩ := H.k.exists_cover Z
  refine (beaches p W i v hm (f ≫ₐ g) c e).symm.unique (Across.symm ?_)
  rw [beach_seq p i c d e, pressIn, Stored.move_seq,
    W.right.parcel_seq _ (press_store hm _) (press_store hm _)]
  exact (beaches p W i v hm f c d).comp (beaches p W i v hm g d e)


variable (μ n : S.Move) (j : Cover g (tUnit _) Z')

local notation "l" => Luff.unit v μ

lemma lake_unit (f : (rainbow p).arr X Y) :
    Across (push η (sig (W.left.link v (tLUnit X)))) (push η (sig (W.left.link v (tLUnit Y))))
      (lake p W m i v ((rainbow p).A.wl (tUnit _) f)) (lake p W m i v f) := by
  rw [push,← sig_map, ← sig_map, across, Functor.mapIso_hom, Functor.mapIso_hom,
    W.left.link_hom, W.left.link_hom, ← lake_band p W i v hm, ← lake_band p W i v hm,
    ← lake_seq p W i v hm, ← lake_seq p W i v hm, Active.wl_unit]

omit hm [V.CI] [WakeLaw] in
lemma tether_hop (s : (l).Ready W j) :
    (tether p A v μ n).hop () X =
      (kite p A l n).hop () X * sig (W.left.link v (tLUnit X)) := by
  have := s.left.iso X
  have := s.left.cord_iso X
  dsimp only [tether,kite]
  rw [trail_eq, trail_eq, ← sig_trans]
  exact congrArg sig (Iso.ext (by rw [asIso_hom,Iso.trans_hom,asIso_hom]; rfl))


theorem tether_sings (s : (l).Ready W j) (eq : μ = m*n) (h : S.Agree core n 1) :
    Sings (tether p A v μ n) ((l).leg W j) (lakes p A W m) := by
  refine ⟨fun _ X => trail_fits _ (s.left.cord_iso X),?_⟩
  rintro i ⟨⟩ X Y f
  rw [Throw.path, Throw.path, tether_hop p W v μ n j s, tether_hop p W v μ n j s,
    map_mul,map_mul,← mul_assoc,← mul_assoc]
  exact ((kite_sings p W l j eq h s hm).pin i () f).trans (lake_unit p W i v hm _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
