module
public import OAI.NumberTheory.BSD.C07.Melt.Launch

import OAI.NumberTheory.BSD.C07.Melt.Lift
import OAI.NumberTheory.BSD.C07.Melt.Insulate
import OAI.NumberTheory.BSD.C14.Box.Point
import OAI.NumberTheory.BSD.C04.Packet.Slot

/-!
Transport for trial hits, through the cone calculation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Trial
open AC

theorem thread_dbox {A : AC} [A.Tensor] {Y Y' N : A.Bundle}
    (j : Y ≅ᵦ Y' ⊗ᵦ N) (Z : A.Bundle) (y z) :
    A.genPoint.hoist (thread j Z) (A.genPoint.dbox _ _ y z) =
      A.genPoint.dbox _ _ (A.genPoint.hoist j y) z := by
  rw [Point.hoist, thread, Point.tug_trans, Point.tug_rightComm,
    Point.tug_tens, Point.tug_refl, Point.hoist]

/-! ## Double thaw bookkeeping -/

section

open HeckeWeil.AR

variable {A : AC} [A.Tensor] {B C D M N S : A.Bundle} (P : A.Point)

theorem hoist_tug (j : B ≅ᵦ C ⊗ᵦ M) (k : C ≅ᵦ D) (z : (P.obj D).DCut) :
    P.hoist j (P.tug k z) =
      P.tug (j.trans (k.tens (.refl M))) (P.dbox _ _ z ⊤) := by
  rw [Point.tug_trans, Point.tug_tens, Point.tug_top]
  rfl

variable (j : S ≅ᵦ B ⊗ᵦ M) (k : B ≅ᵦ D ⊗ᵦ N)

/-- Length formula after a second thaw. -/
theorem thread_len (x : (P.obj (D ⊗ᵦ M)).DCut) (y : (P.obj (D ⊗ᵦ N)).DCut) :
    len (P.tug j (P.hoist (thread k M) x) ⊓ P.hoist j (P.tug k y)) =
    len (P.dbox _ _ x ⊤ ⊓ P.tug (D.rightComm M N) (P.dbox _ _ y ⊤)) := by
  have hy : P.hoist j (P.tug k y) =
      P.tug j (P.tug (thread k M) (P.tug (D.rightComm M N) (P.dbox _ _ y ⊤))) := by
    rw [hoist_tug, Point.tug_trans, thread, Point.tug_trans,
      ← Bundle.rightComm_symm D N M, Point.tug_tug_symm]
  rw [hy, Point.hoist, ← Point.tug_inf, ← Point.tug_inf, Point.len_tug, Point.len_tug]

/-- Comparing the two orders of thawing. -/
theorem thread_square (j' : S ≅ᵦ C ⊗ᵦ N) (k' : C ≅ᵦ D ⊗ᵦ M)
    (sq : k.hom ⊗ₕᵦ M.id ∘ᵦ j.hom =
      (D.rightComm M N).hom ∘ᵦ k'.hom ⊗ₕᵦ N.id ∘ᵦ j'.hom)
    (y : (P.obj (D ⊗ᵦ N)).DCut) :
    P.hoist j (P.tug k y) = P.tug j' (P.hoist (thread k' N) y) := by
  have eq : j.trans (k.tens (.refl M)) = j'.trans (thread k' N) := by
    rw [← Bundle.Hom.comp_assoc] at sq
    exact Bundle.Iso.ext (Obj.Iso.ext_hom (congrArg Bundle.Hom.obj sq))
  rw [hoist_tug, eq, Point.tug_trans]
  rfl

end

variable [RFClosed] {ι κ : Type} [Finite ι] [Finite κ]
  {S : ArithSys} {E : Geo} {T : Thermos S E ι} {U : Thermos S E κ}
  {d : Dial}
  (R : Recipe S E d)

def mist (R : Recipe S E d) (g : Dyad) (r : ℝ) : R.fuel.DCut :=
  S.A.genPoint.dbox _ _ (horizPkt S.coord E (fun _ : Unit => d.cq) () g r) ⊤

namespace Lens
variable (l : Lens T d)

def vertical (x : l.Y.DCut) : (l.X R).DCut :=
  S.A.genPoint.dbox _ _ x ⊤

def horizontal (y : R.fuel.DCut) : (l.X R).DCut :=
  S.A.genPoint.dbox _ _ ⊤ y

theorem fogAt_eq (P : S.A.Point)
    (τ e) :
    R.fogAt T l.i τ l.a l.B l.w P e =
      diagCut l.B
        (fun b => P.dspec _ (l.vertical R (l.box b)))
        (fun g r t =>
          P.dspec _ (l.vertical R (l.pkt g r)) ⊓
          P.dspec _ (l.horizontal R (mist R (g + τ) t)))
        d.ell e := by
  rw [Recipe.fogAt, Board.diagAt]
  refine embed_diagCut (R.spray_embed ..) rfl ?_ ?_ _ _
  · intro b _
    rw [Board.slotAt, ← Recipe.dspec_spray]
    exact congrArg (P.dspec _) (R.sprayAt_dbox_top T l.a l.B l.w S.A.genPoint (l.box b))
  · intro g r t
    rw [Board.rectAt, (R.spray_embed ..).inf, Board.vAt, Board.hAt, ← Recipe.dspec_spray, ← Recipe.dspec_spray]
    apply congrArg₂ (· ⊓ ·)
    · exact congrArg (P.dspec _) (R.sprayAt_dbox_top T l.a l.B l.w S.A.genPoint (l.pkt g r))
    · exact congrArg (P.dspec _) (R.sprayAt_dbox T l.a l.B l.w S.A.genPoint ⊤ _)

theorem fog_eq (τ e) :
    l.fog R τ e =
      diagCut l.B (fun b => l.vertical R (l.box b))
        (fun g r t => l.vertical R (l.pkt g r) ⊓ l.horizontal R (mist R (g + τ) t))
        d.ell e :=
  l.fogAt_eq R S.A.genPoint τ e

variable {l}
  {l' : Lens U d}
  {N : S.A.Bundle}
  {f : l.Y ⟶ᵦ l'.Y} {j : l.Y ≅ᵦ l'.Y ⊗ᵦ N}

theorem Slip.fog (h : l.Slip l' j) (τ e) :
    S.A.genPoint.hoist (thread j R.fuel) (l'.fog R τ e) = l.fog R τ e := by
  rw [fog_eq, fog_eq]
  refine embed_diagCut (Point.hoist_embed ..) h.eq ?_ ?_ _ _
  · intro b hb
    rw [vertical, thread_dbox, h.box b hb, vertical]
  · intro g r t
    unfold vertical horizontal
    rw [Point.hoist_inf, thread_dbox, thread_dbox, Point.hoist_top, h.pkt]

theorem Motion.fog (h : l.Motion l' f) (τ e) :
    (f ⊗ₕᵦ R.fuel.id).fiber.dmap (l'.fog R τ e) ≤ l.fog R τ e := by
  rw [fog_eq, fog_eq]
  refine dmap_diagCut_le _ h.sub ?_ ?_ _ _
  · intro b hb
    exact Point.dmap_dbox_le (h.box b hb) le_top
  · intro g r t
    exact dmap_inf_le (Point.dmap_dbox_le (h.pkt g r) le_top)
      (Point.dmap_dbox_le le_top le_rfl)

theorem Motion.hit (h : l.Motion l' f) (τ e k) :
    (f ⊗ₕᵦ R.fuel.id).fiber.dmap (l'.hit R τ e k) ≤ l.hit R τ e k := by
  cases e with
  | none => exact h.spark R k
  | some e => exact dmap_inf_le (h.spark R k) (h.fog R τ e)

theorem hit_some (τ) (e : ℝ) (k) :
    l.hit R τ e k = l.spark R k ⊓ l.fog R τ e := rfl

theorem Slip.hit (h : l.Slip l' j) (τ e k) :
    S.A.genPoint.hoist (thread j R.fuel) (l'.hit R τ e k) = l.hit R τ e k := by
  cases e with
  | none => exact h.spark R k
  | some e =>
    rw [hit_some, hit_some, Point.hoist_inf, h.spark, h.fog]

variable [LocalPanel.TensorAPI]
variable {m : PktMode} {c K : ℝ}
    (h : T.Valid m c K) (ha : ∀ i, 0 < l.a i)
    {i : ι}

theorem stable_fog (hi : i ≠ l.i) (τ e) :
    (l.vault h R ha i).Stable (l.fog R τ e) := by
  rw [fog_eq]
  refine stable_diagCut ?_ ?_ _ _
  · exact fun b _ => h.stable_vault ha ((h.axes ha).stable_slotCut l.B l.w i b) _ _
  · intro g r t
    exact (h.stable_vault ha ((h.axes ha).pairwise l.B l.w hi g r) _ _).inf
      (h.stable_vault ha (Panel.stable_top _) _ _)

theorem stable_hit (hi : i ≠ l.i) (τ e k) :
    (l.vault h R ha i).Stable (l.hit R τ e k) := by
  cases e with
  | none => exact l.stable_spark h R ha hi k
  | some e =>
    exact (l.stable_spark h R ha hi k).inf (l.stable_fog R h ha hi τ e)

end Lens

variable {R}
variable {X X' : RDiag S.A (goodPrimes E)}

namespace Nook

variable (n : Nook T R X) (n' : Nook U R X')

theorem wing_eq (B w e k) :
    n.wing B w e k = S.A.genPoint.tug (n.slot B w) ((n.lens B w).hit R n.τ e k) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem carries {B C : Box} {u w : ℝ}
    (offset : n'.τ = n.τ)
    {f : T.Y n.a B u ⟶ᵦ U.Y n'.a C w} {g : X.slot B u ⟶ᵦ X'.slot C w}
    (hf : (n.lens B u).Motion (n'.lens C w) f)
    (sq : (n'.slot C w).hom ∘ᵦ g = f ⊗ₕᵦ R.fuel.id ∘ᵦ (n.slot B u).hom)
    (e k) :
    g.fiber.dmap (n'.wing C w e k) ≤ n.wing B u e k := by
  rw [wing_eq, wing_eq, offset]
  change (S.A.genPoint.map g).dmap _ ≤ _
  rw [Point.tug_nat _ _ _ sq]
  exact (Point.tug_embed ..).mono (hf.hit R n.τ e k)

namespace Basic

variable {n} {m : PktMode} {c K : ℝ} (h : n.Basic m c K)
include h

theorem wing_res {B C : Box} (hb : C ≤ B) (w e k) :
    (X.res hb w).fiber.dmap (n.wing C w e k) ≤ n.wing B w e k :=
  n.carries n rfl (h.therm.motion_res d h.pos n.i hb w)
    (n.iso.hom.natural_res hb w) e k

theorem wing_srad (B p) {u w} (hu : u ≤ w) (e k) :
    (X.srad B p hu).fiber.dmap (n.wing B w e k) ≤ n.wing B u e k :=
  n.carries n rfl (h.therm.motion_srad d h.pos n.i B p hu)
    (n.iso.hom.natural_srad B p hu) e k

end Basic
end Nook

namespace Ice

variable {p : Plug ι κ}
variable (R) (ice : Ice T U p d.aq R.fuel) (τ : Dyad)

abbrev wing (a) := (ice.nook R τ a).wing

namespace Valid

variable {ice} {m : PktMode} {c K : ℝ} {a b : ι → ℚ}
  (h : ice.Valid) (hu : U.Valid m c K) (ha : ∀ i, 0 < a i)
include h hu ha

theorem stable_wing [LocalPanel.TensorAPI] {m' : PktMode} {c' K' : ℝ}
    (ht : T.Valid m' c' K') (B w i e k) :
    (ht.panel ha B w i).Stable (ice.wing R τ a B w e k) :=
  h.passive ht hu ha d.aq_pos
    (((ice.nook R τ a).lens B w).stable_hit R hu (p.pos d.aq_pos ha) (p.ne i) τ e k)

variable (hb : ∀ i, 0 < b i)
include hb

theorem mark_wing (i s B w e k) :
    ((T.mark i s a b).slot B w).fiber.dmap (ice.wing R τ b B w e k) ≤
      ice.wing R τ a B w e k :=
  (ice.nook R τ a).carries (ice.nook R τ b) rfl
    (hu.motion_mark d ((p.pad_peg d.aq a).trans (p.pad_peg d.aq b).symm)
      (p.emb i) s B w)
    (congrArg (fun f => BDiag.Hom.slot f B w) (h.mark ha hb i s)) e k

theorem wall_wing {q} (hq : PktMode.axial.Active q) (B w e k) :
    ((T.wall q a b).slot B w).fiber.dmap (ice.wing R τ b B w e k) ≤
      ice.wing R τ a B w e k :=
  (ice.nook R τ a).carries (ice.nook R τ b) rfl
    (hu.motion_wall d ((p.pad_peg d.aq a).trans (p.pad_peg d.aq b).symm)
      (WallPos.pad p.emb q) B w)
    (congrArg (fun f => BDiag.Hom.slot f B w) (h.wall ha hb q hq)) e k

end Valid
end Ice


namespace Nook
open HeckeWeil.AR

variable (n : Nook T R X)
  {p : Plug ι κ} {d' : Dial} (R' : Recipe S E d')
  (ice : Ice T U p d'.aq R'.fuel)
  (τ' : Dyad)
  (B : Box) (w : ℝ)

/-- A second wing, obtained by thawing a foreign axis. -/
def peer : Wing (X.slot B w).DCut :=
  fun e k => n.push B w (ice.wing R' τ' n.a B w e k)

set_option backward.isDefEq.respectTransparency false in
/-- Joint table as a measurement on two axes of the further thaw. -/
theorem peer_joint (hi : ice.Valid) (ha : ∀ i, 0 < n.a i)
    (e k e' k') :
    let b := p.pad d'.aq n.a
    let g := S.A.genPoint
    let x := R.hit U (p.emb n.i) n.τ b B w e k
    let y := R'.hit U p.peg τ' b B w e' k'
    len (n.wing B w e k ⊓ n.peer R' ice τ' B w e' k') =
      len (g.dbox (R.X U b B w) R'.fuel x ⊤ ⊓ g.tug ((U.Y b B w).rightComm R.fuel R'.fuel)
        (g.dbox (R'.X U b B w) R.fuel y ⊤)) := by
  intro b g x y
  have ex : g.hoist (thread ((ice.iso n.a).slot B w) R.fuel) x =
      (n.lens B w).hit R n.τ e k :=
    (hi.slip d ha n.i B w).hit R n.τ e k
  rw [n.wing_eq, ← ex]
  exact thread_len g (n.slot B w) ((ice.iso n.a).slot B w) x y

end Nook

namespace Fridge

variable (family : (i : Index) → Recipe S E i.1.1)
  {F : Fridge S E ι (fun i => (family i).fuel)}
  {i j : Index} {K : ℝ}

/-- Permanent peers coincide with the original measurements. -/
theorem Valid.peer_eq (h : F.Valid K) (hne : i ≠ j) {a} (ha : ∀ k, 0 < a k)
    (τ τ' : Dyad) (B w) :
    ((F.ice i).nook (family i) τ a).peer (family j) (F.left hne) τ' B w =
      (F.ice j).wing (family j) τ' a B w := by
  funext e k
  let g := S.A.genPoint
  let a₁ := Plug.single.pad i.1.1.aq a
  let a₂ := Plug.single.pad j.1.1.aq a
  let y := (family j).hit (F.pair hne) (Plug.left.peg) τ'
    (Plug.left.pad j.1.1.aq a₁) B w e k
  change _ = g.tug (((F.ice j).iso a).slot B w)
    (((F.one j).lens j.1.1 Plug.single.peg a₂ B w).hit (family j) τ' e k)
  have pos : ∀ k, 0 < a₂ k := Plug.single.pos j.1.1.aq_pos ha
  rw [← ((h.right hne).slip j.1.1 pos Plug.single.peg B w).hit]
  exact thread_square g
    (((F.ice i).iso a).slot B w) (((F.left hne).iso a₁).slot B w)
    (((F.ice j).iso a).slot B w) (((F.right hne).iso a₂).slot B w)
    (h.square hne ha (.slot B w)) y

end Fridge
end OAI.NumberTheory.BSD.C07.Trial
