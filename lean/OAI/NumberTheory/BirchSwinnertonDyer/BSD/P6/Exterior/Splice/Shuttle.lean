module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Melt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorNominal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Via

/-!
# Commutation squares from exterior spells

For two splices and maps vertical in each zone, suppose the vertical
maps spell *paired* stationary operations. Then the vertical maps
intertwine the exterior isomorphisms, at the prefix in question.

Both for exact ink spells, and soft spell/stencil.

Application: comparison at the raw-static part of the switch.
* `matched`: agrees at edge of interest (only old-zone vertices needed).
* `go` (nominal), `stroke` (advanced): integral exterior identity
  by `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorNominal`.
* `cut_switch`: passes to exact pins by shuttle.
* `switch`: infinite comparison on raw maps; chooses deep corners
  for each coordinate.
-/

set_option maxHeartbeats 30000

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior.Splice

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Epoch
open Epoch.Roster

variable {I : Type}
variable {e : Epoch} {s t z : Finset ℝ}
variable {hs : e.Zone s} {hz : e.Zone z}
variable {u : I → ℝ} {k l : I → Docking}
variable {p : I → End e.R.W.arch}

variable {X X' : e.Roster hs (Bgt.basic u) k} {Z Z' : e.Roster hz (Bgt.basic u) l}
variable (g : Splice X Z p) (g' : Splice X' Z' p)
variable {d h d' h' : Rise u}

variable {a : (hs.wx u).T} {b : (hz.wx u).T}
variable {D : SplitZone s t z}


private lemma identity {J : Type*} [Finite J]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {P : Type*} [Category* P] [Preadditive P]
    {Y : Sh J T (Obj P)} {i} {x}
    (r : RepAt Y i x) :
    r.Rel r ((Sat.id Y).Γ.app i i (add_zero i).le) (𝟙 x) := by
  rw [Sat.Γ_id,Sat.id_app,show homOfLE (le_refl i) = _ from (rfl : _ = 𝟙 i),
    CategoryTheory.Functor.map_id]
  exact .id _

variable {x : X.Gate d h} {x' : X'.Gate d' h'}
variable {y : Z.Gate d h} {y' : Z'.Gate d' h'}
variable {F : X.y ⟶ X'.y} {G : Z.y ⟶ Z'.y}

lemma shuttle
    {f : Sat X.film X'.film a} {j : Sat Z.film Z'.film b}
    (rel : ((hz.inkPair D u).stack (g.stitch D)).Rel
      ((hz.inkPair D u).stack (g'.stitch D)) f (Sat.id _) j)
    (hx : InkSpell x x' f (F.cut d d')) (hy : InkSpell y y' j (G.cut d d'))
    (resp : G.floor.Respects d.level d'.level) :
    (g.extend.map F ≫ g'.pass.hom).cut d d' =
      (g.pass.hom ≫ G).cut d d' := by
  rw [PCat.cut_comp _ _ (g'.respects _ (g'.deep x' y')), PCat.cut_comp _ _ resp]
  exact (((g.allows D).pins_pass x y).comm ((g'.allows D).pins_pass x' y')
    hx.square hy.square (rel.compares _ _ _ _ _ _ _ _
      (RepBy.rel_send ..) (identity _) (RepBy.rel_send ..))
    ((g.allows D).adds.unit_natural F d d')).symm


variable (S : Spend (Bgt.basic u))

lemma clear : (S.atZone e z).Ok g.pass.hom :=
  fun _ => g.forward.del

lemma stable (hd : g.head ≤ d) : (S.atZone e z).Stable d d g.pass.hom := by
  refine Precision.stable_of_respects (g.clear S) ?_
  rw [g.static]
  intro i r c hr hc
  rw [PMatrix.const_apply,g.respects _ hd i r c hr hc,map_zero]

lemma clearExtend (h : (S.atZone e s).Ok F) : (S.atZone e z).Ok (g.extend.map F) :=
  fun i => (h i).map _

variable {S}

lemma shuttleSoft
    {f : X.Op X' S a} {j : Z.Op Z' S b}
    (rel : ((S.rail.pair hz D).stack (g.stitch D)).Rel
      ((S.rail.pair hz D).stack (g'.stitch D)) f (Sat.id _) j)
    (hx : Stencil S x x' f F) (hy : Stencil S y y' j G) :
    (S.atZone e z).cut d d' (g.extend.map F ≫ g'.pass.hom)
      ((g.clearExtend S hx.stable.ok).comp (g'.clear S)) =
    (S.atZone e z).cut d d' (g.pass.hom ≫ G)
      ((g.clear S).comp hy.stable.ok) := by
  rw [(g'.stable S (g'.deep x' y')).cut_comp (g.clearExtend S hx.stable.ok),
    hy.stable.cut_comp (g.clear S)]
  exact (((g.allows D).soft_pins_pass S x y).comm
    ((g'.allows D).soft_pins_pass S x' y')
    hx.spell.square hy.spell.square
    (rel.compares _ _ _ _ _ _ _ _ (RepBy.rel_send ..) (identity _) (RepBy.rel_send ..))
    ((g.allows D).adds.unitPM_natural (S.atZone e s) (S.atZone e t) (S.atZone e z)
      (S.rail.kron hz D) hx.stable.ok
      (g.clearExtend S hx.stable.ok) d d')).symm


/-! ## Static switch -/

include g
include g' in
lemma shift_fee (D : SplitZone s t z) {m m' : Finset Bool} :
    Stack.Fee (D.tm hz u) (D.tm hz u)
      (X'.hat d' h' m' - X.hat d h m) 0 (Z'.hat d' h' m' - Z.hat d h m) := by
  rw [Stack.fee_iff,map_zero,add_zero, sub_le_iff_le_add',← g.hat D,← g'.hat D]
  erw [← TMap₂.add₁,add_sub_cancel]

lemma coeff (i) : (X.band i).coeff = (Z.band i).coeff :=
  congrArg (Wrd.ins (.plus e.V) ()) (congrFun g.cutoff i)

lemma bandEdge {j} (hj : j ∈ s) (i) :
    (X.band i).edge j = (Z.band i).edge j := by
  unfold Ribbon.edge
  rw [X.band_leaves,Z.band_leaves,g.leaves]
  split
  · exact congrFun (g.spur hj) i
  · rfl


include g'

private lemma matched :
    g.wing.step.GoMatch X.lay X'.lay Z.lay Z'.lay where
  root := g.rx
  root' := g'.rx
  coeff i := g.coeff i
  coeff' i := g'.coeff i
  edge i := by
    change (X'.band i).edge X.root = (Z'.band i).edge Z.root
    rw [g'.bandEdge X.root_fits,g.root]


omit g g' in
private lemma solid_unit {C : Context} (W : WX C) : W.unitTray.Solid :=
  W.station.slotNil (W.blank_unit (.clear _)).valid


variable [Nonempty I]
variable (M : X.Move X') (N : Z.Move Z')

lemma go (D : SplitZone s t z) :
    (g.stitch D).stack.Rel (g'.stitch D).stack M.go (Sat.id _) N.go :=
  have : Nonempty (hz.wx u).α := ‹Nonempty I›
  (g.peel D).rel_go (g'.peel D) (g.matched g') (solid_unit _) M.switch N.switch

lemma stroke (D : SplitZone s t z) {m m' : Finset Bool}
    (hx : X.Pays X' d h m d' h' m')
    (hy : Z.Pays Z' d h m d' h' m') :
    (g.stitch D).stack.Rel (g'.stitch D).stack
      (M.stroke d h m d' h' m') (Sat.id _) (N.stroke d h m d' h' m') :=
  (g.stitch D).rel_advance_first _ (g.go g' M N D)
    (M.credit hx) (N.credit hy) (g.shift_fee g' D)


include x x' y y' in
lemma cut_switch
    (hx : X.Funded X' d h d' h')
    (hy : Z.Funded Z' d h d' h') :
    (g.extend.map M.raw ≫ g'.pass.hom).cut d d' =
      (g.pass.hom ≫ N.raw).cut d d' := by
  refine g.shuttle g' (D := g.diff) ?_ (M.spell x x' hx) (N.spell y y' hy) (N.respects y y' hy)
  have rel :=
    (hz.inkPair g.diff u).rel (g.stroke g' M N g.diff (hx Finset.univ) (hy Finset.univ))
  erw [WX.Paint.push_id] at rel
  exact rel


lemma switch_live (hx : X'.Live) (hy : Z'.Live) :
    g.extend.map M.raw ≫ g'.pass.hom = g.pass.hom ≫ N.raw := by
  refine ((M.static.extend _).comp g'.static).ext (g.static.comp N.static) ?_
  refine PMatrix.ext fun i r c => ?_
  let d' := g'.head ⊔ Rise.const _ ((Z'.y.l i).d r)
  obtain ⟨h',x',y'⟩ := g'.gate (d := d') le_sup_left
  obtain ⟨dx,hx⟩ := (M.leads hx).adequate d'
  obtain ⟨dy,hy⟩ := (N.leads hy).adequate d'
  let d := (dx ⊔ dy) ⊔ (g.head ⊔ Rise.const _ ((g.extY.l i).d c))
  obtain ⟨h,x,y⟩ := g.gate (d := d) (le_sup_left.trans le_sup_right)
  obtain ⟨tx,hx⟩ := hx h; obtain ⟨ty,hy⟩ := hy h
  let t := tx ⊔ ty ⊔ h'
  have ht : h' ≤ t := le_sup_right
  exact congrArg (fun f => f.mat i ⟨r,le_max_right ..⟩ ⟨c,(le_max_right ..).trans (le_max_right ..)⟩)
    (g.cut_switch g' (x:=x) (x':=x'.rise ht) (y:=y) (y':=y'.rise ht) M N
      (hx _ _ (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left))
      (hy _ _ (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_left)))


omit [Nonempty I] in
lemma switch :
    g.extend.map M.raw ≫ g'.pass.hom = g.pass.hom ≫ N.raw := by
  apply PCat.point_ext; intro i
  rw [Functor.map_comp,Functor.map_comp]
  rcases ((Z'.a i).mask).eq_empty_or_nonempty with h | h
  · exact ((Z'.point i).good.dead hz fun _ => h).eq_of_tgt _ _
  exact (g.point i).switch_live (g'.point i)
    (M.pull ((Bgt.basic u).change_point i)) (N.pull ((Bgt.basic u).change_point i))
    (fun _ => show (X'.a i).mask.Nonempty from g'.masks.symm ▸ h) (fun _ => h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior.Splice
