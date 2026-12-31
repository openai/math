module
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib.RibTape
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Rudder

/-!
Square calculus for naturality in one varying packet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Lanyard

open LatticeModifications PIT Filter

variable {I : Type} {M : Machine I} {U : UFrame I}
variable {a b c p q r : Batch M.N}

/-- A commuting square on tapes, almost everywhere. -/
def Lineup (U : UFrame I) (d : Tape M a b) (e : Tape M p q)
    (f : Tape M a p) (g : Tape M b q) : Prop :=
  (f.seq e).Same U (d.seq g)

namespace Lineup

variable {d : Tape M a b} {e : Tape M p q}
  {f : Tape M a p} {g : Tape M b q}

theorem trans (h : Lineup U d e f g) {i : Tape M b c} {j : Tape M q r}
    {l} (k : Lineup U i j g l) :
    Lineup U (d.seq i) (e.seq j) f l := by
  rw [Lineup, ← Tape.assoc f, Tape.assoc d]
  refine (Tape.Same.seq h (.refl _)).trans ?_
  rw [Tape.assoc]
  exact .seq (.refl _) k

theorem wl (h : Lineup U d e f g) (x) :
    Lineup U (d.wl x) (e.wl x) (f.wl x) (g.wl x) := by
  rw [Lineup, ← Tape.wl_seq, ← Tape.wl_seq]
  exact Tape.Same.wl h _

theorem wr (h : Lineup U d e f g) (x) :
    Lineup U (d.wr x) (e.wr x) (f.wr x) (g.wr x) := by
  rw [Lineup, ← Tape.wr_seq, ← Tape.wr_seq]
  exact Tape.Same.wr h _


theorem replace (h : Lineup U d e f g) {d' e'}
    (l : Tape.Same U d' d) (r : Tape.Same U e' e) :
    Lineup U d' e' f g :=
  (Tape.Same.seq (.refl _) r).trans (Tape.Same.trans h (l.symm.seq (.refl _)))

theorem alter (h : Lineup U d e f g) {f' g'}
    (l : Tape.Same U f' f) (r : Tape.Same U g' g) :
    Lineup U d e f' g' :=
  (l.seq (.refl _)).trans (Tape.Same.trans h (.seq (.refl _) r.symm))

private theorem all (f : Tape M a p) : f.Uses U (fun _ => ⊤) :=
  .of_forall fun _ _ _ => Stored.supports_top _ _

theorem left (f : Tape M a p) {i : Tape M b c} (h : i.Clear) :
    Lineup U (i.wl a) (i.wl p) (f.wr b) (f.wr c) :=
  (all f).interchange (h _ (fun _ => ⊥)) (.of_forall fun _ => disjoint_bot_right)

theorem right {i : Tape M a b} (h : i.Clear) (f : Tape M p q) :
    Lineup U (i.wr p) (i.wr q) (f.wl a) (f.wl b) :=
  ((h _ (fun _ => ⊥)).interchange (all f) (.of_forall fun _ => disjoint_bot_left)).symm

end Lineup

/-- Square for a pair of latches, simultaneously in both directions. -/
structure Turn (U : UFrame I) (d : Latch M a b) (e : Latch M p q)
    (f : Tape M a p) (g : Tape M b q) : Prop where
  hom : Lineup U d.hom e.hom f g
  inv : Lineup U d.inv e.inv g f


namespace Turn

variable {d : Latch M a b} {e : Latch M p q} {f : Tape M a p} {g : Tape M b q}

theorem symm (h : Turn U d e f g) : Turn U d.symm e.symm g f :=
  ⟨h.inv, h.hom⟩

theorem trans (h : Turn U d e f g) {i : Latch M b c} {j : Latch M q r}
    {l} (k : Turn U i j g l) :
    Turn U (d.trans i) (e.trans j) f l :=
  ⟨h.hom.trans k.hom, k.inv.trans h.inv⟩

theorem wl (h : Turn U d e f g) (x) :
    Turn U (d.wl x) (e.wl x) (f.wl x) (g.wl x) :=
  ⟨h.hom.wl _, h.inv.wl _⟩

theorem wr (h : Turn U d e f g) (x) :
    Turn U (d.wr x) (e.wr x) (f.wr x) (g.wr x) :=
  ⟨h.hom.wr _, h.inv.wr _⟩

theorem left (f : Tape M a p) (i : Latch M b c) :
    Turn U (i.wl a) (i.wl p) (f.wr b) (f.wr c) :=
  ⟨.left _ i.clear, .left _ i.clear_inv⟩

theorem right (i : Latch M a b) (f : Tape M p q) :
    Turn U (i.wr p) (i.wr q) (f.wl a) (f.wl b) :=
  ⟨.right i.clear _, .right i.clear_inv _⟩


theorem make (i : d.Inverts U) (j : e.Inverts U) (h : Lineup U d.hom e.hom f g) :
    Turn U d e f g := by
  refine ⟨h, (i.cancel_left _ _).mp ?_⟩
  refine Tape.Same.trans ?_ (i.hom_inv_seq _).symm
  rw [← Tape.assoc]
  refine (Tape.Same.seq (Tape.Same.symm h) (.refl _)).trans ?_
  rw [Tape.assoc, ← Tape.seq_id f]
  -- f may now have acquired an identity
  rw [Tape.assoc, Tape.id_seq]
  exact .seq (.refl _) j.hom_inv

theorem cast (i : d.Inverts U) (j : e.Inverts U) (g : Tape M b q) :
    Turn U d e (d.cast e g) g :=
  make i j (d.cast_hom j g)

theorem forward (i : d.Inverts U) (j : e.Inverts U) (f : Tape M a p) :
    Turn U d e f (d.symm.cast e.symm f) :=
  (cast i.symm j.symm f).symm

theorem rib {x : Rib a b} {y : Rib p q}
    (h : (x.band.seq g) = f.seq y.band) :
    Turn U (.rib x) (.rib y) f g :=
  make (Latch.rib_inverts _) (Latch.rib_inverts _) (show (f.seq y.band).Same U (x.band.seq g) from
    h ▸ .refl _)


theorem halt (f : Tape M a p) : Turn U (still a) (still p) f f :=
  rib (by rw [Rib.band_refl, Rib.band_refl, Tape.id_seq, Tape.seq_id])

theorem letL (f : Tape M a p) : Turn U (loose a) (loose p) (f.wl _) f :=
  rib (Rib.band_left_nat _)

theorem letR (f : Tape M a p) : Turn U (looseR a) (looseR p) (f.wr _) f :=
  rib (Rib.band_right_nat _)

theorem bend1 (f : Tape M a p) (b c) :
    Turn U (bend a b c) (bend p b c) ((f.wr _).wr _) (f.wr _) :=
  rib (Rib.band_assoc_left ..)

theorem bend2 (a) (f : Tape M b q) (c) :
    Turn U (bend a b c) (bend a q c) ((f.wl _).wr _) ((f.wr _).wl _) :=
  rib (Rib.band_assoc_mid ..)

theorem bend3 (a b) (f : Tape M c r) :
    Turn U (bend a b c) (bend a b r) (f.wl _) ((f.wl _).wl _) :=
  rib (Rib.band_assoc_right ..)

theorem swap2 (a) (f : Tape M b q) :
    Turn U (swap a b) (swap a q) (f.wl _) (f.wr _) :=
  rib (Rib.band_braid_right ..)


theorem rake1 (f : Tape M a p) (b c) :
    Turn U (rake a b c) (rake p b c) ((f.wr _).wr _) ((f.wr _).wr _) :=
  (bend1 ..).trans ((left ..).trans (bend1 ..).symm)

theorem rake3 (a b) (f : Tape M c r) :
    Turn U (rake a b c) (rake a b r) (f.wl _) ((f.wl _).wr _) :=
  (bend3 ..).trans (((swap2 ..).wl _).trans (bend2 ..).symm)

theorem hoe2 (a) (f : Tape M b q) (c) :
    Turn U (hoe a b c) (hoe a q c) ((f.wr _).wl _) (f.wr _) :=
  (bend2 ..).symm.trans (((swap2 ..).wr _).trans (bend1 ..))

theorem hoe3 (a b) (f : Tape M c r) :
    Turn U (hoe a b c) (hoe a b r) ((f.wl _).wl _) ((f.wl _).wl _) :=
  (bend3 ..).symm.trans ((right ..).trans (bend3 ..))

theorem slip3 (a b) (f : Tape M c r) (x) :
    Turn U (slip a b c x) (slip a b r x) ((f.wr _).wl _) ((f.wl _).wr _) :=
  (bend3 ..).trans (((hoe2 ..).wl _).trans (bend2 ..).symm)

theorem slip4 (a b c) {x y} (f : Tape M x y) :
    Turn U (slip a b c x) (slip a b c y) ((f.wl _).wl _) ((f.wl _).wl _) :=
  (bend3 ..).trans (((hoe3 ..).wl _).trans (bend3 ..).symm)


theorem fender3 (s r) (f : Tape M p q) (e v w) :
    Turn U (fender s r p e v w) (fender s r q e v w)
      ((f.wl _).wr _) ((((f.wl _).wr _).wl _).wr _) :=
  (bend1 ..).symm.trans ((((bend3 ..).wr _).trans (bend2 ..)).wr _)

theorem fender45 (s r q) {e v e' v' : Batch M.N} (f : Tape M (e.mul v) (e'.mul v')) (w) :
    Turn U (fender s r q e v w) (fender s r q e' v' w)
      ((f.wr _).wl _) (((f.wl _).wl _).wr _) :=
  (bend2 ..).symm.trans (((right ..).trans (bend3 ..)).wr _)

end Turn

/-! Elementary inversions. -/

theorem bend_inv (a b c : Batch M.N) : (bend a b c).Inverts U :=
  Latch.rib_inverts _

theorem swap_inv (a b : Batch M.N) : (swap a b).Inverts U :=
  Latch.rib_inverts _

theorem rake_inv (a b c : Batch M.N) : (rake a b c).Inverts U :=
  (bend_inv ..).trans (((swap_inv ..).wl _).trans (bend_inv ..).symm)

theorem hoe_inv (a b c : Batch M.N) : (hoe a b c).Inverts U :=
  (bend_inv ..).symm.trans (((swap_inv ..).wr _).trans (bend_inv ..))


theorem slip_inv (a b c x : Batch M.N) : (slip a b c x).Inverts U :=
  (bend_inv ..).trans (((hoe_inv ..).wl _).trans (bend_inv ..).symm)

theorem fender_inv (s r q e v w : Batch M.N) : (fender s r q e v w).Inverts U :=
  (bend_inv ..).symm.trans ((((bend_inv ..).wr _).trans (bend_inv ..)).wr _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Lanyard
