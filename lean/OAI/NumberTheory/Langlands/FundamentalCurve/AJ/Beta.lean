module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Desk.Post
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Projection comparison on wires -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open scoped Ac

variable {C D : Ac} {U U' V V' W W' : C}
    {a : Mor U U'} {b : Mor V V'} {c : Mor W W'}
    {f : IsoA U V} {g : IsoA U' V'} {i : IsoA V W} {j : IsoA V' W'}

def Rail (a : Mor U U') (b : Mor V V') (f : IsoA U V) (g : IsoA U' V') :=
  a ≫ₐ g.hom = f.hom ≫ₐ b

namespace Rail

theorem id (a : Mor U U') : Rail a a (.refl U) (.refl U') := by simp [Rail]

theorem triv (f : IsoA U V) : Rail (aid U) (aid V) f f := by simp [Rail]

theorem back (h : Rail a b f g) : Rail b a f.symm g.symm := by
  simp only [Rail,IsoA.symm_hom] at *
  apply f.hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← h]
  simp

theorem step (h : Rail a b f g) (k : Rail b c i j) :
    Rail a c (f.trans i) (g.trans j) := by
  rw [Rail] at *
  rw [IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, h,
    Mor.seq_assoc, k, Mor.seq_assoc]

theorem map (F : AF C D) (h : Rail a b f g) :
    Rail (F.map a) (F.map b) (F.iso f) (F.iso g) := by
  change F.map _ ≫ₐ F.map _ = F.map _ ≫ₐ _
  rw [← F.map_seq, ← F.map_seq]
  exact congrArg _ h

theorem atIso {F G : AF C D} (t : AT F G) (e : IsoA U V) :
    Rail (t.app _) (t.app _) (F.iso e) (G.iso e) :=
  (t.natural _).symm

variable [SemTensor C]

theorem tensor (h : Rail a b f g) {U U' V V' : C} {c : Mor U U'} {d : Mor V V'}
    {i : IsoA U V} {j : IsoA U' V'} (k : Rail c d i j) :
    Rail (a ⊗ₐ c) (b ⊗ₐ d) (f.tensor i) (g.tensor j) := by
  change _ ≫ₐ _ ⊗ₐ _ = _ ⊗ₐ _ ≫ₐ _
  rw [Rail] at h k
  rw [← tMap_seq, ← tMap_seq, h,k]

theorem assoc (a : Mor U U') (b : Mor V V') (c : Mor W W') :
    Rail ((a ⊗ₐ b) ⊗ₐ c) (a ⊗ₐ b ⊗ₐ c) (tAssoc ..) (tAssoc ..) :=
  tAssoc_nat ..

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal



namespace Desk
variable {A : T.Atlas} [A.Valid]
    {S : Scene y L .bare} {w u : NNReal} {a : Date A L w} {b : Date A L u}
    (d : Desk S a) (e : Desk S b)


abbrev W (S : Scene y L .bare) (X) := (S.bundle X).obj

/-- Part of the comparison from joint to separate batch. -/
def split (X Y) : IsoA (W S (X ⊗ₒ Y) ⊗ₒ d.V.obj) (W S X ⊗ₒ W S Y ⊗ₒ d.V.obj) :=
  ((S.pairIso X Y).symm.tensor (.refl _)).trans (tAssoc ..)

def beta (X Y) : IsoA (d.J.c (W S X ⊗ₒ W S Y)) (W S X ⊗ₒ d.J.c (W S Y)) :=
  (d.J.c.iso (S.pairIso X Y)).trans <|
  (d.J.ciso _).trans <|
  (d.split X Y).trans <|
  (.tensor (.refl _) (d.J.ciso Y).symm)

theorem bnat {X' Y'} (f : Mor X X') (g : Mor Y Y') :
    Rail (d.J.c.map (S.cf f ⊗ₐ S.cf g)) (S.cf f ⊗ₐ d.J.c.map (S.cf g))
      (d.beta X Y) (d.beta X' Y') := by
  have r {X Y} (u : Mor X Y) : Rail (d.J.c.map (S.cf u)) (S.cf u ▷ₐ d.V.obj)
      (d.J.ciso X) (d.J.ciso Y) :=
    congrArg S.R.obj.map (d.J.iso.natural u)
  have p : Rail (S.cf f ⊗ₐ S.cf g) (S.cf (f ⊗ₐ g)) (S.pairIso ..) (S.pairIso ..) :=
    S.pair_nat f g
  exact (p.map _).step <|
    (r (f ⊗ₐ g)).step <|
    ((p.back.tensor (.id _)).step (.assoc ..)).step <|
    .tensor (.id _) (r g).back

variable {d e}

theorem Post.bnat {f} (p : Post d e f) (X Y) :
    Rail (p.map.app _) (W S X ◁ₐ p.map.app _) (d.beta X Y) (e.beta X Y) := by
  have r (X) : Rail (p.map.app (W S X)) (W S X ◁ₐ p.base) (d.J.ciso X) (e.J.ciso X) :=
    p.fits X
  have k : Rail (aid _) (W S X ◁ₐ aid (W S Y)) (S.pairIso X Y).symm
      (S.pairIso X Y).symm := by rw [tMap_aid]; exact .triv _
  exact (Rail.atIso p.map _).step <|
    (r _).step <|
    ((k.tensor (.id _)).step (.assoc ..)).step <|
    .tensor (.id _) (r _).back

variable (d)

/-- Comparator on the input wires for evaluating `split`. -/
def part (S : Scene y L .bare) (X Y Z) :
    IsoA (W S ((X ⊗ₒ Y) ⊗ₒ Z)) (W S X ⊗ₒ W S (Y ⊗ₒ Z)) :=
  ((S.F.toAF.seq S.R.obj).iso (tAssoc ..)).trans (S.pairIso ..).symm

theorem split_ev (X Y) :
    Rail (d.ev (X ⊗ₒ Y)) (W S X ◁ₐ d.ev Y)
      (part S X Y (A.tapeWire w)) (d.split X Y) := by
  let Z := A.tapeWire w
  have s :
      (S.pairIso X Y).hom ▷ₐ W S Z ≫ₐ (S.pairIso _ _).hom ≫ₐ S.cf (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ W S X ◁ₐ (S.pairIso Y Z).hom ≫ₐ (S.pairIso ..).hom :=
    congrArg S.R.obj.map (S.F.assoc ..)
  have ev (U) : (S.pairIso U Z).hom ≫ₐ d.ev U = W S U ◁ₐ d.π := by
    change _ ≫ₐ (S.pairIso ..).inv ≫ₐ _ = _
    simp
  rw [Rail]
  apply (((S.pairIso X Y).tensor (.refl (W S Z))).trans
    (S.pairIso ..)).hom_isIso.cancel_left.mp
  change ((S.pairIso X Y).hom ▷ₐ _ ≫ₐ _) ≫ₐ d.ev _ ≫ₐ
      (S.pairIso ..).inv ▷ₐ _ ≫ₐ (tAssoc ..).hom =
    ((S.pairIso X Y).hom ▷ₐ _ ≫ₐ _) ≫ₐ (S.cf _ ≫ₐ (S.pairIso ..).inv) ≫ₐ _
  simp only [Mor.seq_assoc]
  rw [raₐ% ev, raₐ% s, IsoA.hom_inv_seq, ← wl_seq, ev]
  rw [raₐ% wr_seq_wl, raₐ% tMap_seq_tMap, IsoA.hom_inv, Mor.seq_aid]
  simpa only [tMap_aid] using! tAssoc_nat (aid (W S X)) (aid (W S Y)) d.π

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
