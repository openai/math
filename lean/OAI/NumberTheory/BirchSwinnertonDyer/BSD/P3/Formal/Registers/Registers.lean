module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.PanelTags.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Dispatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Travel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceGuard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Transmission

/-!
# Slot presentations of the formal interiors

At high poles `file_high` identifies the meromorphic slot maps
with injections into the colimit. For a Laurent jet, `draw_tape`
identifies the marked slot maps with projections from the limit.

This file defines:
* `Filed`: the formal meromorphic and Laurent objects;
* `fold`: formal star restriction; `give`: coefficient arrow;
* `file`: injection of a slot at any allowed pole;
* `draw`: projection from a formal jet to a marked slot.

These give Ind-Pro presentations by the limit/colimit results of
Display. We spell out some basic formulas for each, and how
to read star restrictions by clearing denominators with pins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Formal.Registers

open Raw P4 Wide SharedCat Common Raw.Cabin

variable {C : Context} (D : Sheet C) (a : Spokes) (M : FAb) (n : Node)

abbrev tags := (desk C).per (D.wide a M)

/-- Formal value (same as `(D.tag a M).f` for a wheel). -/
abbrev Filed := ((tags D a M).tag n.panel).f

variable {D a} {E : Sheet C} {a' : Spokes}

def fold (p : Pass D E a a') : Filed D a M n ⟶ Filed E a' M n :=
  ((desk C).panel_maps (p.nodeReady n M)).f

lemma fold_move {a a' : Wheel C n} (d : D ≤ E) (s : a.val ≤ a'.val) :
    (move_maps d le_rfl s M).f = fold M n (Pass.ofWheel d s) :=
  FTag.Maps.child_congr _ _ (by rw [move_app]) .f

lemma fold_comp {F : Sheet C} {c} (p : Pass D E a a') (q : Pass E F a' c) :
    fold M n p ≫ fold M n q = fold M n (p.trans q) := by
  refine ((FTag.Maps.relates _).comp (FTag.Maps.relates _)).unique
    (FTag.Maps.relates _) ?_ .f
  rw [← Functor.map_comp, Panel.map_map]
  congr 1
  exact Panel.congr_map (p.shift_shift q _) _

variable (D a) {M} {N : FAb}

/-- Coefficient arrow (same as `(D.coeff_maps a f).f` for a wheel). -/
def give (f : M ⟶ N) : Filed D a M n ⟶ Filed D a N n :=
  ((desk C).panel_maps (n.panel.ready (D.coeff_fits a f))).f

/-! Meromorphic. -/

variable (M) (S : Finset Nat.Primes)
local notation "σ" => Splaces ℚ S

abbrev stamp := (tags D a M).M S

variable {D a} {b : Cabin C} (h : b.Covers D a) (h' : b.Covers E a')
variable {o o' : Ceiling}

private lemma raise (X : Wide (Place ℚ) (Curr C)) (s : Allowed σ o) :
    ∃ i : X.OpenPole σ, o ≤ i.val ∧ 0 ≤ i.val := by
  obtain ⟨i,m⟩ := X.exists_open_pole (S := σ) (o ⊔ 0)
  refine ⟨i,sup_le_iff.mp (fun v => ?_)⟩
  by_cases e : v ∈ σ
  · exact m v e
  simpa [i.property.2 v e] using s v e

lemma as_leg (s : Allowed σ o) :
    ∃ u : b.val M (b.upper D a o) ⟶ (D.wide a M).M σ,
      u ≫ ((D.wide a M).mero σ).arrow = h.send M o ∧
      Feeds (stamp D a M S).ba ((incl C).map u) := by
  obtain ⟨⟨i,hi,si⟩,le,-⟩ := raise S (D.wide a M) s
  let e := b.res M (b.upper_mono D a le) ≫ (h.imageE M hi).hom
  refine ⟨e ≫ (D.wide a M).ofE σ hi si.allowed, ?_, ?_⟩
  · rw [Category.assoc,ofE_arrow, h.send_eq M hi le]
    exact Category.assoc ..
  rw [Functor.map_comp]
  exact ((tags D a M).boundedE S hi si.allowed).pre _


/-- Injection into actual M. -/
def first (s : Allowed σ o) := (as_leg M S h s).choose

lemma first_send (s : Allowed σ o) :
    first M S h s ≫ ((D.wide a M).mero σ).arrow = h.send M o :=
  (as_leg M S h s).choose_spec.1

lemma first_bounded (s : Allowed σ o) :
    Feeds (stamp D a M S).ba ((incl C).map (first M S h s)) :=
  (as_leg M S h s).choose_spec.2

/-- Meromorphic leg. -/
def file (s : Allowed σ o) :
    (incl C).obj (b.val M (b.upper D a o)) ⟶ Filed D a M (.glob S) :=
  (stamp D a M S).cert (first_bounded M S h s)

instance (s : Allowed σ o) : Mono (first M S h s) := by
  have : Mono (first M S h s ≫ _) := (first_send M S h s).symm ▸ h.mono_send M o
  exact mono_of_mono _ ((D.wide a M).mero σ).arrow

instance (s : Allowed σ o) : Mono (file M S h s) :=
  (stamp D a M S).cert_mono _ ((tags D a M).mero_k S)

lemma file_res (s : Allowed σ o) (s' : Allowed σ o') (e : o ≤ o') :
    (incl C).map (b.res M (b.upper_mono _ _ e)) ≫ file M S h s' = file M S h s := by
  refine FTag.cert_pre _ _ _ _ ?_
  rw [← Functor.map_comp]; congr 1
  rw [← cancel_mono ((D.wide a M).mero σ).arrow, Category.assoc,first_send,first_send,h.res_send M e]

/-- At high poles, exactly the injection in the ind-colimit. -/
lemma file_high (s : Allowed σ o) (ho : (D.wide a M).High o) :
    file M S h s = (incl C).map (h.imageE M ho).hom ≫ (tags D a M).post S ho s := by
  refine (FTag.cert_pre _ _ _ _ ?_).symm
  rw [← Functor.map_comp]; congr 1
  rw [← cancel_mono ((D.wide a M).mero σ).arrow, Category.assoc,first_send,
    ofE_arrow,h.imageE_total]

lemma file_fold (s : Allowed σ o) (s' : Allowed σ o') (p : Pass D E a a')
    (le : b.top D a o ≤ b.top E a' o') :
    file M S h s ≫ fold M (.glob S) p =
      (incl C).map ((h.receives h' M p.star).upper le).res ≫ file M S h' s' := by
  refine FTag.Maps.square _ _ _ _ ?_
  rw [← Functor.map_comp,← Functor.map_comp]; congr 1
  rw [← cancel_mono ((E.wide a' M).mero σ).arrow, Category.assoc,Category.assoc,
    first_send]
  change first M S h s ≫ (D.shift E a a' M).mapM _ ≫ _ = _
  rw [Hom.mapM_arrow,← Category.assoc,first_send,h.send_shift h' M p.sheet p.star le]

lemma file_give {M N : FAb} (s : Allowed σ o) (f : M ⟶ N) :
    file M S h s ≫ give D a (.glob S) f =
      (incl C).map ((b.upper D a o).map (b.change f)) ≫ file N S h s := by
  refine FTag.Maps.square _ _ _ _ ?_
  rw [← Functor.map_comp,← Functor.map_comp]; congr 1
  rw [← cancel_mono ((D.wide a N).mero σ).arrow, Category.assoc,Category.assoc,first_send]
  change first M S h s ≫ (D.coeff a f).mapM _ ≫ _ = _
  rw [Hom.mapM_arrow,← Category.assoc,first_send,h.send_coeff]

private lemma mono_mapped {A : Type*} [Category* A] [Abelian A]
    {x y : A} {t : FTag x} {u : FTag y} {f : x ⟶ y}
    (p : t.Maps u f) [Mono f] (k : IsZero u.k) : Mono p.f := by
  refine FTag.mono_via_epi t.bf _ fun i e => ?_
  rw [p.bf,← Category.assoc] at e
  have z : i ≫ p.b = 0 :=
    (u.ses.lift_f _ e).symm.trans (by rw [k.eq_of_tgt (u.ses.lift _ e) 0,zero_comp])
  have : i = 0 := by
    rw [← cancel_mono t.ba, ← cancel_mono f, Category.assoc,← p.ba,
      ← Category.assoc,z]; simp
  rw [this,zero_comp]

lemma mono_fold_glob (p : Pass D E a a) (i : Inflate D E a) :
    Mono (fold M (.glob S) p) := by
  let f := D.shift E a a M
  have : IsIso f := i.isIso p.src M
  have : IsIso f.mapTotal :=
    ⟨(inv f).mapTotal,
     by rw [← Hom.mapTotal_comp, IsIso.hom_inv_id,Hom.mapTotal_id],
     by rw [← Hom.mapTotal_comp, IsIso.inv_hom_id,Hom.mapTotal_id]⟩
  have : Mono ((Node.glob S).panel.map f (p.nodeReady (.glob S) M)) := by
    change Mono (f.mapM _)
    refine @mono_of_mono _ _ _ _ _ _ ((E.wide a M).mero σ).arrow ?_
    rw [Hom.mapM_arrow]
    infer_instance
  exact mono_mapped ((desk C).panel_maps (p.nodeReady (.glob S) M))
    ((tags E a M).mero_k S)

/-! Laurent. -/

variable (D a) (v : Place ℚ) (k l : ℝ)

abbrev Jet := ((tags D a M).J v k).f

abbrev leg : Jet D a M v k ⟶ Filed D a M (.laur v) :=
  (tags D a M).inlet v k

variable {D a}

/-- Projection on the marked-slot side of `tape`. -/
def draw : Jet D a M v k ⟶ (incl C).obj (b.val M (b.slice D a v k l)) :=
  (tags D a M).proj v k l ≫ (incl C).map (h.tape M v k l).inv

lemma draw_tape :
    draw M h v k l ≫ (incl C).map (h.tape M v k l).hom = (tags D a M).proj v k l := by
  rw [draw,Category.assoc,← Functor.map_comp,Iso.inv_hom_id,(incl C).map_id,Category.comp_id]

variable {k k' l l' : ℝ}

lemma draw_res (hl : l' ≤ l) :
    draw M h v k l ≫ (incl C).map (b.res M (b.slice_anti _ _ _ le_rfl hl)) =
      draw M h v k l' := by
  rw [← cancel_mono ((incl C).map (h.tape M v k l').hom), draw_tape,Category.assoc,
    ← Functor.map_comp, ← h.tape_tr M v le_rfl hl,Functor.map_comp, ← Category.assoc,draw_tape]
  exact (tags D a M).coneJet v k |>.w ((homOfLE hl).op)

lemma draw_rise (hk : k' ≤ k) :
    (tags D a M).rise v hk ≫ draw M h v k' l =
      draw M h v k l ≫ (incl C).map (b.res M (b.slice_anti _ _ _ hk le_rfl)) := by
  rw [← cancel_mono ((incl C).map (h.tape M v k' l).hom), Category.assoc,draw_tape,
    Category.assoc,← Functor.map_comp,← h.tape_tr M v hk le_rfl,Functor.map_comp, ← Category.assoc,draw_tape]
  exact (tags D a M).rise_proj ..

abbrev Rate (D E : Sheet C) (a a') (M) (v : Place ℚ) :=
  ((D.shift E a a' M).localMap v).Allows

/-- Laurent fold on a jet, with formula whenever depths permit and
there is the marked slot comparison. -/
lemma fold_draw (p : Pass D E a a') (hk : Rate D E a a' M v k k') :
    ∃ f : Jet D a M v k ⟶ Jet E a' M v k',
      leg D a M v k ≫ fold M (.laur v) p = f ≫ leg E a' M v k' ∧
      ∀ {l l'}, Rate D E a a' M v l l' →
        ∀ r : b.Reads M D E a a' v k l k' l',
          f ≫ draw M h' v k' l' =
            draw M h v k l ≫ (incl C).map (r.sends (h.receives h' M p.star)).res := by
  obtain ⟨f,x,y⟩ := (tags D a M).laur_wire (tags E a' M) hk
    ((desk C).panel_maps (p.nodeReady (.laur v) M))
  refine ⟨f,x,fun {l l'} hl r => ?_⟩
  rw [← cancel_mono ((incl C).map (h'.tape M v k' l').hom),Category.assoc,draw_tape,
    Category.assoc, ← Functor.map_comp, ← h.tape_shift h' M v p.sheet p.star r hk hl,
    Functor.map_comp,← Category.assoc,draw_tape]
  exact y hl

lemma give_draw {M N : FAb} (f : M ⟶ N) (k) :
    ∃ g : Jet D a M v k ⟶ Jet D a N v k,
      leg D a M v k ≫ give D a (.laur v) f = g ≫ leg D a N v k ∧
      ∀ l, g ≫ draw N h v k l =
        draw M h v k l ≫ (incl C).map ((b.slice D a v k l).map (b.change f)) := by
  obtain ⟨g,x,y⟩ := (tags D a M).laur_wire (tags D a N) ((D.coeff_fits a f v).refl k)
    ((desk C).panel_maps ((Panel.laur v).ready (D.coeff_fits a f)))
  refine ⟨g,x,fun l => ?_⟩
  rw [← cancel_mono ((incl C).map (h.tape N v k l).hom), Category.assoc,draw_tape,
    Category.assoc,← Functor.map_comp,← h.tape_coeff v f,Functor.map_comp,
    ← Category.assoc,draw_tape]
  exact y _

private lemma mono_wide
    {X Y : Wide (Place ℚ) (Curr C)} (f : X ⟶ Y) [IsIso f] (r : (Panel.laur v).Ready f) :
    Mono ((desk C).panel_maps r).f := by
  have s : (Panel.laur v).Ready (inv f) := by rintro _ _ ⟨⟩
  have e : ((desk C).panel_maps r).f ≫ ((desk C).panel_maps s).f = 𝟙 _ := by
    refine ((FTag.Maps.relates _).comp (FTag.Maps.relates _)).unique (.id _) ?_ .f
    rw [← Functor.map_comp, Panel.map_map, Panel.congr_map (IsIso.hom_inv_id f),
      Panel.map_id,(incl C).map_id]
  exact SplitMono.mono ⟨_,e⟩

lemma mono_fold_laur (p : Pass D E a a) (i : Inflate D E a) :
    Mono (fold M (.laur v) p) := by
  have := i.isIso p.src M
  exact mono_wide v _ _

/-! The conditions on depth and reading in fold_draw.
We use this for **regular input**, including to reconstruct arbitrary
input by clearing denominators with a sheet increase. -/

lemma depth_zero (p : Pass D E a a') : Rate D E a a' M v 0 0 :=
  p.integral M v (by simp)

open P2.Rx

include h h' in
lemma regular (p : Pass D E a a') (hl' : 0 ≤ l') :
    ∃ l, Rate D E a a' M v l l' ∧ b.Reads M D E a a' v 0 l 0 l' := by
  by_cases n : a.root = a'.root
  · exact ⟨l', (p.strict n M v).refl _, b.reads_same M p.sheet n v le_rfl le_rfl⟩
  have g := (a'.spoke a.root).guards_revPrice v hl'
  have d := (a'.spoke a.root).revPrice_nonneg v hl'
  exact ⟨_,p.allows_depth M n d hl' g, h.reads_guard h' M v p.sheet p.star n d hl' g⟩

section Clear
variable (m : RootLift D E a o)
include h m

lemma clear_cover : b.Covers E a := by
  refine ⟨?_,h.face,h.valid⟩
  intro i hi
  obtain rfl|n := eq_or_ne i a.root
  · exact h.root
  · change E i ≠ _ at hi; rw [← m.off i n] at hi; exact h.room hi

lemma clear_top (q) : b.top D a (o + q) = b.top E a q := by
  rw [top, top,b.rect_add _ h.root m.root (fun i n => (m.off i n).symm),map_add,
    rise_apply _ _ o, add_assoc]

lemma clear_mero : b.top D a o = b.top E a 0 := by
  simpa using clear_top h m 0

omit m
variable (lift : RootLift D E a (Finsupp.single v (-k)))
include lift

lemma clear_laur (x) :
    Rate D E a a M v (k + x) x ∧
    b.Reads M D E a a v k (k + x) 0 x := by
  have u (t) : b.top D a (Finsupp.single v (-(k+t))) =
      b.top E a (Finsupp.single v (-t)) := by
    rw [neg_add,Finsupp.single_add,clear_top h lift]
  constructor
  · have f := allows_of_pin lift.le h.valid M
      (v := v) (t := -k) (by rw [lift.root,P2.Pole.uniform_single]) (k+x)
    rwa [add_comm k,add_assoc,add_neg_cancel,add_zero,add_comm x] at f
  refine b.reads_of_both M (by simpa using (u 0).le) ?_
  rw [← u, add_max,add_zero]

end Clear

/-! Localization. -/

variable (D a)

def loc : Filed D a M (.glob S) ⟶ Filed D a M (.laur v) :=
  ((desk C).jump_maps _ (Node.toLaur S v)).f

lemma loc_move (a : Wheel C (.glob S)) :
    (move_maps (a := a) (b := a.up (Node.toLaur S v))
      (le_refl D) (Node.toLaur S v) le_rfl M).f = loc D a.val M S v :=
  FTag.Maps.child_congr _ _ (by rw [move_up]; rfl) .f

variable {D a}

lemma loc_fold (p : Pass D E a a') :
    loc D a M S v ≫ fold M (.laur v) p =
      fold M (.glob S) p ≫ loc E a' M S v :=
  ((FTag.Maps.relates _).comp (FTag.Maps.relates _)).unique
    ((FTag.Maps.relates _).comp (FTag.Maps.relates _)) (by
      rw [← Functor.map_comp,← Functor.map_comp,Node.map_jump]) .f

lemma file_loc (s : Allowed σ (Finsupp.single v (-k))) :
    ∃ f : (incl C).obj (b.val M (b.upper D a (Finsupp.single v (-k)))) ⟶ Jet D a M v k,
      file M S h s ≫ loc D a M S v = f ≫ leg D a M v k ∧
      ∀ l, f ≫ draw M h v k l = (incl C).map (b.res M (b.upper_slice D a v k l)) := by
  obtain ⟨g,x,y⟩ := h.read M v k
  refine ⟨(incl C).map g ≫ ((tags D a M).J v k).total, ?_, fun l => ?_⟩
  · rw [Category.assoc,leg,PanelTags.total_inlet]
    refine FTag.Maps.square _ _ _ _ ?_
    rw [← Functor.map_comp,← Functor.map_comp,x,← first_send M S h s,
      Category.assoc]
    rw [Node.jump_laur, Wide.loc]
  rw [← cancel_mono ((incl C).map (h.tape M v k l).hom),
    Category.assoc,draw_tape,Category.assoc,PanelTags.total_proj,
    ← Functor.map_comp, y,Functor.map_comp]

/-! Supply from wiring. -/

def offer :
    D.W.obj M.obj ⟶ b.val M (b.upper D a 0) :=
  (h.room.rectSec M).inv ≫ b.res M ((b.cover_le_page D a).trans (b.page_le_upper D a))

lemma allows_zero : Allowed σ 0 := fun _ _ => le_rfl

lemma offer_first :
    offer M h ≫ first M S h (allows_zero S) =
      (D.seed a).app M ≫ Node.jump (D.wide a M) (Node.glob S).glob_empty_le := by
  rw [← cancel_epi (h.room.rectSec M).hom, ← cancel_mono ((D.wide a M).mero σ).arrow,
    Category.assoc,Category.assoc,first_send,offer,Category.assoc,Iso.hom_inv_id_assoc]
  erw [Category.assoc,Category.assoc,Node.jump_glob,enlarge_arrow]
  change _ = (h.room.rectSec M).hom ≫ D.trigger a M
  rw [h.seed, Covers.sendPage_def,P2.Folio.Sends.res_comp_assoc]

def tap (D : Sheet C) {n} (a : Wheel C n) (M) :
    (incl C).obj (D.W.obj M.obj) ⟶ Filed D a.val M n :=
  (D.tag a M).cert (D.tap_factors a M)

lemma tap_glob {a : Wheel C (.glob S)} (h : b.Covers D a.val) :
    tap D a M = (incl C).map (offer M h) ≫ file M S h (allows_zero S) := by
  refine (FTag.cert_pre _ _ _ _ ?_).symm
  rw [← Functor.map_comp, offer_first]
  rfl

private lemma by_certificate {A : Type*} [Category* A] [Abelian A]
    {X Y U V : A} {t : FTag X} {u : FTag Y} {f : X ⟶ Y}
    (p : t.Maps u f) (i : U ⟶ V) {x : V ⟶ X} {y : U ⟶ Y}
    (h : Feeds t.ba x) (g : Feeds u.ba y) (e : i ≫ x ≫ f = y) :
    u.cert g = i ≫ t.cert h ≫ p.f := by
  rw [← Category.assoc,t.cert_pre h i (h.pre i) rfl,
    p.square _ (𝟙 _) g (by rw [Category.assoc, e, Category.id_comp]),
    Category.id_comp]

lemma tap_laur {a : Wheel C (.laur v)} (h : b.Covers D a.val) :
    tap D a M =
      (incl C).map (offer M h) ≫ file M S h (allows_zero S) ≫ loc D a.val M S v := by
  refine by_certificate _ _ _ _ ?_
  rw [← Category.assoc,← Functor.map_comp,← Functor.map_comp,offer_first]
  erw [Category.assoc,Node.jump_jump]
  rfl

end BSD.P3.Formal.Registers

end OAI.NumberTheory.BirchSwinnertonDyer
