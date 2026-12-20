module
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C07.Pair.One.Entry
public import OAI.NumberTheory.BSD.C07.Horiz.Point.API
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
public import OAI.NumberTheory.BSD.C07.Horiz.Translation
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C07.Pair.One.Suffix
import OAI.NumberTheory.BSD.C07.Pair.One.Direct
import OAI.NumberTheory.BSD.C14.Box.PointSpec
import OAI.NumberTheory.BSD.C14.Box.Embed
import OAI.NumberTheory.BSD.C04.Slot.Point
import OAI.NumberTheory.BSD.C04.Packet.Slot
import OAI.NumberTheory.BSD.C14.Tape.DMap
import OAI.NumberTheory.BSD.C14.Dual.Tensor

/-!
# Realizing pairs on packet systems

We take a vertical column of a packet system and use the ordinary
horizontal supply. To enter the rich system constructed here, the main input
is the C04 diagonal bound, transported from each subbox.
-/

noncomputable section

section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {G : Type*}

namespace AC.Point

variable (P : A.Point) (B C : A.Bundle)

theorem embed_dleft : Embed C.rank (P.dleft B C) := P.dboxLeft_embed ..

theorem embed_dright : Embed B.rank (P.dright B C) := P.dboxRight_embed ..

end AC.Point

namespace C07.PairInput

open AC

/-- A Point bundle with panel on specialisations. -/
structure Axis (P : A.Point) (G : Type*) where
  obj : A.Bundle
  panel : Panel (P.obj obj).DCut G
  specializes (g : G) (d : ℝ) : panel.pkt g d ∈ Set.range (P.dspec obj)

variable {P : A.Point}

namespace Axis

variable (X Y Y' : Axis P G) (B : A.Bundle)

def left : Panel (P.obj (X.obj ⊗ᵦ B)).DCut G :=
  (P.embed_dleft X.obj B).panel X.panel

def right : Panel (P.obj (B ⊗ᵦ X.obj)).DCut G :=
  (P.embed_dright B X.obj).panel X.panel

theorem right_stable (x : (P.obj B).DCut) :
    (X.right B).Stable (P.dleft B X.obj x) := by
  apply Panel.stable_of_le
  intro g d
  unfold right
  rw [P.len_dleft, Embed.panel_pkt, Embed.panel_width,
    P.dleft_apply, P.dright_apply, ← P.dbox_eq_inf]

  obtain ⟨y, hy⟩ := X.specializes g d
  rw [← hy, P.len_dbox_dspec_right, ← P.len_dspec _ y, hy, X.panel.len_pkt,
    DCut.len_top, P.vol_obj, mul_assoc]

theorem right_comm : (Y.right X.obj).Comm (X.left Y.obj) :=
  fun _ _ => Y.right_stable _ _

def pair : Coupling (P.obj (X.obj ⊗ᵦ Y.obj)).DCut G :=
  ⟨X.left Y.obj, Y.right X.obj⟩

theorem fits {B : Box} {s : Box → (P.obj X.obj).DCut} [Infinite G]
    (hs : BoxLaw B s) (hx : ∀ {b}, b ≤ B → X.panel.Stable (s b)) :
    (X.pair Y).GlobalFits B (P.dleft X.obj Y.obj ∘ s) where
  law := (P.embed_dleft ..).boxLaw hs
  vh := (X.right_comm Y).symm
  stable hb := ⟨(P.embed_dleft ..).panel_stable (hx hb), Y.right_stable _ _⟩

/-- A shortening arrow between widths, at a label. -/
structure Cuts (Y Y' : Axis P G) (g : G) (d : ℝ)
    (f : P.obj Y'.obj ⟶ₒ P.obj Y.obj) : Prop where
  width : Y.panel.width = Y'.panel.width + d
  ker : f.dker = Y.panel.pkt g d
  pkt (c) : f.dmap (Y.panel.pkt g c) = Y'.panel.pkt g (c - d)
  pkt_of_ne (i) (hi : i ≠ g) (c) : f.dmap (Y.panel.pkt i c) = Y'.panel.pkt i c

variable {Y Y'} {g : G} {d : ℝ} {f : P.obj Y'.obj ⟶ₒ P.obj Y.obj}

theorem Cuts.on_left (h : Cuts Y Y' g d f)
    {x : (P.obj B).DCut} (hx : x ∈ Set.range (P.dspec B)) :
    (P.tensHom (P.obj B).id f).dmap (P.dleft B Y.obj x) = P.dleft B Y'.obj x := by
  have htop : f.dmap ⊤ = ⊤ := by
    rw [← Y.panel.pkt_of_ge g le_rfl, h.pkt, h.width, add_sub_cancel_right,
      Y'.panel.pkt_of_ge g le_rfl]
  obtain ⟨x,rfl⟩ := hx
  rw [P.dleft_apply, P.dleft_apply, P.dmap_id_tensHom_dbox_dspec, htop]

theorem Cuts.shortens (h : Cuts Y Y' g d f) :
    (X.pair Y).Shortens (X.pair Y') g d
      (P.tensHom (P.obj X.obj).id f).dmap where
  width := h.width
  map_sup := Hom.dmap_sup _
  len_map x := by rw [Hom.len_dmap, P.dker_id_tensHom, h.ker]; rfl
  pkt c := (P.dmap_id_tensHom_dbox_top f X.obj (Y.panel.pkt g c)).trans
    (congrArg (P.dright X.obj Y'.obj) (h.pkt c))
  pkt_of_ne i hi c := (P.dmap_id_tensHom_dbox_top f X.obj (Y.panel.pkt i c)).trans
    (congrArg (P.dright X.obj Y'.obj) (h.pkt_of_ne i hi c))
  vwidth := rfl
  vpkt i b := h.on_left X.obj (X.specializes i b)

theorem Cuts.shortensBox (h : Cuts Y Y' g d f) {s : Box → (P.obj X.obj).DCut}
    (hs : ∀ b, s b ∈ Set.range (P.dspec X.obj)) (B : Box) :
    (X.pair Y).ShortensBox B (P.dleft X.obj Y.obj ∘ s) (P.dleft X.obj Y'.obj ∘ s)
      (X.pair Y') g d (P.tensHom (P.obj X.obj).id f).dmap where
  toShortens := h.shortens X
  map_slot {_} _ := h.on_left _ (hs _)

end Axis

abbrev W := {w : ℚ // 0 < w}

structure Supply (Y : W → Axis P G) : Prop where
  width (w) : (Y w).panel.width = w.val
  rank (w) : (Y w).obj.rank = w.val
  shorten (w w' : W) (d : ℚ) (hd : 0 ≤ d) (hw : w.val = w'.val + d) (g : G) :
    ∃ f, (Y w).Cuts (Y w') g d f
  test (w v) : Coupling.RatTest ((Y w).right (Y v).obj) ((Y v).left (Y w).obj)

theorem Supply.direct [Infinite G] {Y : W → Axis P G} (h : Supply Y) (w v) :
    Coupling.DirectAt ⟨(Y w).right (Y v).obj, (Y v).left (Y w).obj⟩ ⊥ ⊤ := by
  refine Coupling.directAt_of_rat _ _ ((Y v).right_comm (Y w)) ?_ ?_
  · unfold total Axis.right Axis.left
    rw [DCut.len_top, P.vol_obj, Bundle.rank_tens, Embed.panel_width, Embed.panel_width,
      h.rank, h.rank, h.width, h.width, mul_comm]

  intro g d hd hd'
  change (d : ℝ) < (Y w).panel.width at hd'
  rw [h.width] at hd'
  let w' : W := ⟨w.val - d, sub_pos.mpr (by exact_mod_cast hd')⟩
  obtain ⟨f,hf⟩ := h.shorten w w' d hd (sub_add_cancel ..).symm g
  exact ⟨_, inferInstance, (Y v).pair (Y w'), _, hf.shortens _, h.test w' v⟩

abbrev L (P : A.Point) (B : A.Bundle) := (P.obj B).DCut

def dIso {B C : A.Bundle} (e : P.obj B ≅ₒ P.obj C) : RIso (L P C) (L P B) :=
  ⟨e.dmapIso, e.len_dmap⟩

theorem dIso_tens {B C D F : A.Bundle}
    (e : P.obj B ≅ₒ P.obj C) (f : P.obj D ≅ₒ P.obj F) (x y) :
    dIso (P.tensIsoMap e f) (P.dbox C F x y) =
      P.dbox B D (dIso e x) (dIso f y) :=
  P.dmap_tensHom_dbox_epi e.surjective f.surjective x y

section

variable (P) (B C D : A.Bundle)

def assoc : RIso (L P (B ⊗ᵦ (C ⊗ᵦ D))) (L P ((B ⊗ᵦ C) ⊗ᵦ D)) :=
  dIso (P.mapIso (Bundle.assoc B C D))

def rear : RIso (L P ((B ⊗ᵦ D) ⊗ᵦ C)) (L P (B ⊗ᵦ (C ⊗ᵦ D))) :=
  (assoc P B D C).symm.trans
    (dIso (P.tensIsoMap (.refl _) (P.mapIso (Bundle.braid C D))))

theorem assoc_dbox (x y z) :
    assoc P B C D (P.dbox B _ x (P.dbox C D y z)) =
      P.dbox _ D (P.dbox B C x y) z :=
  P.dbox_assoc ..

theorem rear_dbox (x y z) :
    rear P B C D (P.dbox _ C (P.dbox B D x z) y) =
      P.dbox B _ x (P.dbox C D y z) := by
  rw [rear, RIso.trans_apply, ← assoc_dbox, RIso.symm_apply_apply, dIso_tens]
  exact congrArg (P.dbox B _ x) (P.dbox_braid ..)

end

theorem left_specializes {B : A.Bundle} (D : A.Bundle) {x : L P B}
    (hx : x ∈ Set.range (P.dspec B)) :
    P.dleft B D x ∈ Set.range (P.dspec (B ⊗ᵦ D)) := by
  obtain ⟨x,rfl⟩ := hx
  exact ⟨x ⊗ᵈ (⊤ : D.DCut), by rw [P.dspec_tens, P.dspec_top]; rfl⟩

namespace Axis

variable (V X Y : Axis P G)

abbrev add (V : Axis P G) (D : A.Bundle) : Axis P G where
  obj := V.obj ⊗ᵦ D
  panel := V.left D
  specializes _ _ := left_specializes D (V.specializes _ _)

theorem upper_add {B : Box} {s : Box → L P V.obj}
    (h : (V.pair X).GlobalUpper B (P.dleft V.obj X.obj ∘ s))
    (D : A.Bundle) :
    ((V.add D).pair X).GlobalUpper B
      (P.dleft (V.obj ⊗ᵦ D) X.obj ∘ (P.dleft V.obj D ∘ s)) := by
  -- Insert D in the middle.
  let e := (assoc P V.obj X.obj D).symm.trans (rear P V.obj X.obj D).symm
  let f := e ∘ P.dleft (V.obj ⊗ᵦ X.obj) D
  have hf : Embed (1 * D.rank) f := e.embed.comp (P.embed_dleft ..)
  have box (x y) :
      f (P.dbox V.obj X.obj x y) =
        P.dbox _ X.obj (P.dleft V.obj D x) y := by
    unfold f
    rw [Function.comp_apply, P.dleft_apply, P.dleft_apply]
    unfold e
    rw [RIso.trans_apply, ← assoc_dbox, RIso.symm_apply_apply, ← rear_dbox,
      RIso.symm_apply_apply]
  have hp : hf.coupling (V.pair X) = (V.add D).pair X := by
    apply Coupling.ext
    · exact Panel.ext rfl (funext fun _ => funext fun _ => box _ _)
    · refine Panel.ext rfl (funext fun g => funext fun d => ?_)
      exact (box ⊤ (X.panel.pkt g d)).trans (by rw [map_top]; rfl)
  have hs : f ∘ (P.dleft V.obj X.obj ∘ s) =
      P.dleft (V.obj ⊗ᵦ D) X.obj ∘ (P.dleft V.obj D ∘ s) :=
    funext fun _ => box _ _
  rw [← hp, ← hs]
  exact hf.globalUpper h

theorem trial_direct
    (hd : Coupling.DirectAt ⟨X.right Y.obj, Y.left X.obj⟩ ⊥ ⊤)
    {lo hi : L P V.obj} (h : lo ≤ hi)
    (hl : lo ∈ Set.range (P.dspec V.obj)) (hu : hi ∈ Set.range (P.dspec V.obj)) :
    Coupling.DirectAt
      ⟨X.right (V.obj ⊗ᵦ Y.obj),
        (P.embed_dleft _ X.obj).panel (Y.right V.obj)⟩
      (P.dleft _ X.obj (P.dleft V.obj Y.obj lo))
      (P.dleft _ X.obj (P.dleft V.obj Y.obj hi)) := by
  let e := assoc P V.obj Y.obj X.obj
  have hf := P.embed_dright V.obj (Y.obj ⊗ᵦ X.obj)
  have hp : e.embed.coupling (hf.coupling ⟨X.right Y.obj, Y.left X.obj⟩) =
      ⟨X.right (V.obj ⊗ᵦ Y.obj), (P.embed_dleft _ X.obj).panel (Y.right V.obj)⟩ := by
    apply Coupling.ext
    · refine Panel.ext rfl (funext fun g => funext fun d => ?_)
      exact (assoc_dbox P V.obj Y.obj X.obj ⊤ ⊤ (X.panel.pkt g d)).trans
        (by rw [P.dbox_top]; rfl)
    · exact Panel.ext rfl (funext fun _ => funext fun _ => assoc_dbox ..)
  have hs (x) : e (P.dleft V.obj (Y.obj ⊗ᵦ X.obj) x) =
      P.dleft _ X.obj (P.dleft V.obj Y.obj x) := by
    rw [P.dleft_apply, ← P.dbox_top]
    exact assoc_dbox ..
  rw [← hp, ← hs, ← hs]
  apply e.embed.directAt
  obtain ⟨l,rfl⟩ := hl
  obtain ⟨u,rfl⟩ := hu
  refine hd.spectator hf (u := len l) (v := len u) ((P.embed_dleft ..).mono h) ?_ ?_
  all_goals intro x; rw [P.dleft_apply, P.dright_apply, ← P.dbox_eq_inf, P.len_dbox_dspec_left]

theorem trial [Infinite G] {B : Box} {s : Box → L P V.obj} {w : ℝ}
    (hs : BoxLaw B s) (hsp : ∀ b, s b ∈ Set.range (P.dspec V.obj))
    (hw : X.panel.width = w) (hr : X.obj.rank = w)
    (hd : Coupling.DirectAt ⟨X.right Y.obj, Y.left X.obj⟩ ⊥ ⊤) :
    (V.pair Y).AppendsTrialBox B (P.dleft V.obj Y.obj ∘ s)
      (P.dleft _ X.obj ∘ (P.dleft V.obj Y.obj ∘ s)) ((V.add Y.obj).pair X)
      ((P.embed_dleft _ X.obj).panel (Y.right V.obj))
      w (P.dleft _ X.obj) where
  map_sup := map_sup _
  map_inf := map_inf _
  len_map x := by rw [P.len_dleft, hr, mul_comm]
  vwidth := rfl
  vpkt _ _ := rfl
  hwidth := rfl
  hpkt _ _ := rfl
  width := hw
  map_slot _ := rfl
  vy := (P.embed_dleft _ _).panel_comm (V.right_comm Y).symm
  xy _ _ := X.right_stable _ _
  stable _ := (P.embed_dleft _ _).panel_stable (Y.right_stable _ _)
  direct I hI u t _ hut ht := by
    simp only [← (P.embed_dleft _ _).map_withAge]
    have sp (t) : withAge s I t ∈ Set.range (P.dspec V.obj) := by
      unfold withAge
      split
      · exact hsp _
      · exact ⟨_, P.dspec_bot _⟩
    refine V.trial_direct X Y hd ?_ (sp _) (sp _)
    unfold withAge
    split
    · next hu => rw [dite_eq_left (hu.trans_le hut)]; exact hs.mono ⟨le_rfl,hut⟩ ⟨hI,ht⟩
    · exact bot_le

end Axis

/-- A vertical box system satisfying the upper bound against all
horizontal axes. -/
structure Seed (B : Box) (Y : W → Axis P G) where
  V : Axis P G
  slot : Box → L P V.obj
  law : BoxLaw B slot
  stable {b} : b ≤ B → V.panel.Stable (slot b)
  specializes (b) : slot b ∈ Set.range (P.dspec V.obj)
  upper (w) : (V.pair (Y w)).GlobalUpper B (P.dleft _ _ ∘ slot)

namespace Seed

variable {B : Box} {Y : W → Axis P G} (S : Seed B Y)

abbrev add (D : A.Bundle) : Seed B Y where
  V := S.V.add D
  slot := P.dleft _ D ∘ S.slot
  law := (P.embed_dleft _ D).boxLaw S.law
  stable hb := (P.embed_dleft _ D).panel_stable (S.stable hb)
  specializes b := left_specializes D (S.specializes b)
  upper w := S.V.upper_add (Y w) (S.upper w) D

abbrev site (w : W) : PairSite G where
  L := L P (S.V.obj ⊗ᵦ (Y w).obj)
  slot := P.dleft _ _ ∘ S.slot
  p := S.V.pair (Y w)

theorem shorten (h : Supply Y)
    (w w' : W) (d : ℚ) (hd : 0 ≤ d) (hw : w.val = w'.val + d) :
    (S.site w).CanShorten B (S.site w') d := by
  intro g
  obtain ⟨f,hf⟩ := h.shorten w w' d hd hw g
  exact ⟨_, hf.shortensBox S.V S.specializes B⟩

variable [Infinite G]

theorem family (h : Supply Y) :
    PairSite.RichFamily B (fun i : Seed B Y × W => i.1.site i.2) where
  fits i := i.1.V.fits (Y i.2) i.1.law i.1.stable
  upper i := i.1.upper i.2
  widen := by
    rintro ⟨S,w⟩ d hd
    exact ⟨⟨S, ⟨w.val + d, add_pos w.property hd⟩⟩, S.shorten h _ _ _ hd.le rfl⟩
  narrow := by
    rintro ⟨S,w⟩ d hd hd'
    change (d : ℝ) < (Y w).panel.width at hd'
    rw [h.width] at hd'
    exact ⟨⟨S, ⟨w.val - d, sub_pos.mpr (by exact_mod_cast hd')⟩⟩,
      S.shorten h _ _ _ hd.le (sub_add_cancel ..).symm⟩
  trial := by
    rintro ⟨S,v⟩ w hw
    exact ⟨⟨S.add (Y v).obj, ⟨w,hw⟩⟩, _, _,
      S.V.trial (Y ⟨w,hw⟩) (Y v) S.law S.specializes (h.width _) (h.rank _) (h.direct _ _)⟩

/-- Entering the rich system. Includes extra spectator D
and reidentifying horizontal bundle by any point isomorphism. -/
theorem rich (h : Supply Y) (w : W) {D Z : A.Bundle}
    (e : P.obj Z ≅ₒ P.obj ((Y w).obj ⊗ᵦ D))
    (p : Coupling (L P (S.V.obj ⊗ᵦ Z)) G)
    (vp : ∀ g d, p.v.pkt g d = P.dleft _ Z (S.V.panel.pkt g d))
    (vw : p.v.width = S.V.panel.width)
    (hp : ∀ g d, p.h.pkt g d = P.dright S.V.obj Z
      (dIso e (P.dleft _ D ((Y w).panel.pkt g d))))
    (hw : p.h.width = (Y w).panel.width) :
    PairRich B (P.dleft _ Z ∘ S.slot) p := by
  let r := (rear P S.V.obj (Y w).obj D).trans
    (dIso (P.tensIsoMap (.refl _) e))
  have box (x y) :
      r (P.dbox _ (Y w).obj (P.dleft S.V.obj D x) y) =
        P.dbox S.V.obj Z x (dIso e (P.dleft _ D y)) := by
    unfold r
    rw [RIso.trans_apply, P.dleft_apply, rear_dbox, dIso_tens]
    rfl
  have left (x) :
      r (P.dleft _ (Y w).obj (P.dleft S.V.obj D x)) =
        P.dleft S.V.obj Z x := by
    rw [P.dleft_apply, box, map_top, (dIso e).embed.top]
    rfl
  have right (y) :
      r (P.dright _ (Y w).obj y) = P.dright S.V.obj Z (dIso e (P.dleft _ D y)) := by
    simpa only [P.dright_apply, map_top] using box ⊤ y
  have cp : r.embed.coupling ((S.add D).site w).p = p :=
    Coupling.ext
      (Panel.ext vw.symm (funext fun g => funext fun d => (left _).trans (vp g d).symm))
      (Panel.ext hw.symm (funext fun g => funext fun d => (right _).trans (hp g d).symm))
  have cs : r ∘ ((S.add D).site w).slot = P.dleft _ Z ∘ S.slot :=
    funext fun _ => left _
  rw [← cp, ← cs]
  exact (family h).rich ⟨S.add D,w⟩ r

end Seed
end C07.PairInput
end OAI.NumberTheory.BSD

end

namespace OAI.NumberTheory.BSD.C07.PairInput

open HeckeWeil.AR ShaFiniteness Stage Obj AC
open scoped HeckeWeil.AR.DualLen

section

variable {A : AC} [A.Tensor] {P : A.Point}
  {pr : Set Nat.Primes} {V : PlaceEnv A pr} {rel : Relabel V}
  {R : RDiag A pr} {ι : Type} {a : ι → ℝ} {v : PacketData ι R}
  {B C : Box}

abbrev axis (hP : P.Good V.place)
    {Y : A.Bundle} {d : ℝ} {y : Dyad → ℝ → Y.DCut}
    (hy : LocalPanel V Y d y) : Axis P Dyad where
  obj := Y
  panel := hy.point hP
  specializes _ _ := ⟨_,rfl⟩

def verticalSlot (P : A.Point) (R : RDiag A pr) (B : Box) (w : ℝ) :=
  P.dspec _ ∘ R.slotCut B w

variable (hR : R.Pre V) (hP : P.Good V.place)
  (hv : PacketLaw V rel ι R a v) (w : ℝ) (i : ι)

include hR

theorem age_tile (h : C ≤ B) (u : ℝ) (hu : u ≤ C.h) :
    let f := P.dspec _ ∘ (R.res h w).fiber.dmap
    let x := ageCut C (R.slotCut C w) u
    let a := withAge (verticalSlot P R B w) C.band u
    f x = a ∧
    ∀ g d, f (x ⊓ v C w i g d) = a ⊓ (hv.point hP B w i).pkt g d := by
  dsimp only [Function.comp_apply]
  rcases le_or_gt u 0 with h₀|h₀
  · simp [ageCut_of_nonpos h₀, withAge, h₀.not_gt]
  rw [ageCut_of_le h₀ hu, withAge, dite_eq_left h₀]
  have h' : (⟨C.band, u, h₀⟩ : Box) ≤ C := ⟨le_rfl,hu⟩
  constructor
  · rw [hR.res_slotCut h h']; rfl
  intro g d
  have e := (hv.res h w i).dmap_inf_pkt
    (hv.stable_slotCut C w i ⟨C.band,_,h₀⟩) g d
  rw [hv.pkt, hR.res_slotCut h h'] at e
  rw [e]
  exact (hv.law B w i).point_inf hP (hv.stable_slotCut B w i _) _ _

theorem upper [SlotAPI]
    {Y : A.Bundle} {d : ℝ} {y : Dyad → ℝ → Y.DCut}
    (hy : LocalPanel V Y d y)
    (hd : ∀ C, Diagonal.Bound C (a i) d (ageCut C (R.slotCut C w)) (v C w i) y) :
    ((axis hP (hv.law B w i)).pair (axis hP hy)).GlobalUpper B
      (P.dleft (R.slot B w) Y ∘ verticalSlot P R B w) := by
  refine Coupling.Suffix.globalUpper ?_
    ((P.embed_dleft _ _).boxLaw (hR.boxLaw_dspec hP B w))
  intro C h
  let f := P.dspec _ ∘ (R.res h w).fiber.dmap
  let arrow := (R.res h w).fiber ⊗ₕ Y.fiber.id
  let F := P.dspec (R.slot B w ⊗ᵦ Y) ∘ arrow.dmap
  have eq (x y) : F (x ⊗ᵈ y) = P.dbox (R.slot B w) Y (f x) (P.dspec Y y) := by
    dsimp only [f,F,arrow,Function.comp_apply]
    have hy : Function.Surjective Y.fiber.id := Function.surjective_id
    rw [Hom.dmap_tens_epi (hR.res_fiber_surjective h w) hy, P.dspec_tens]
    rfl
  unfold f at eq
  refine Coupling.suffix_of_bound (hd C) F
    (fun x y => (P.gap_dspec_le ..).trans (arrow.gap_dmap_le x y)) ?_ ?_ ?_
  · rw [Function.comp_apply, P.len_dleft, verticalSlot, Function.comp_apply,
      P.len_dspec, hR.len_slotCut h, ← hR.slot_rank C w]
    rfl
  · intro u hu
    rw [eq, P.dspec_top, (age_tile hR hP hv w i h u hu.2).1]
    exact (P.embed_dleft ..).map_withAge _ _
  · intro u hu g d k
    rw [eq, (age_tile hR hP hv w i h u hu.2).2,
      ← (P.embed_dleft ..).map_withAge, P.dbox_eq_inf, P.dbox_inf_left, inf_assoc]
    rfl

end

open RankCircuits.EC Horiz

variable [PktPanelAPI] {S : ArithSys} {E : Geo} {P : S.A.Point}

theorem x_panel (S : ArithSys) (E : Geo) (w : W) :
    LocalPanel (S.goodEnv E) (Z S.coord w.val) w.val
      (fun g : Dyad => pkt S.coord E w.val g) :=
  pkt_localPanel S E (Set.Subset.refl (goodPrimes E)) w.property

abbrev x_axis (hP : P.Good (S.goodEnv E).place) (w : W) :=
  axis hP (x_panel S E w)

theorem supply [PktAPI] [UnaryShortening] [StrictDirect]
    (hP : P.Good (S.goodEnv E).place) :
    Supply (x_axis hP) where
  width _ := rfl
  rank w := rank_Z S.coord w.property
  shorten w w' d hd hw g := by
    have hww : w'.val ≤ w.val := hw ▸ le_add_of_nonneg_right hd
    obtain ⟨f,-,hk,h,h'⟩ := UnaryShortening.exists_arrow S E P hP hww g
    have e : (w.val : ℝ) = (w'.val : ℝ) + d := by exact_mod_cast hw
    have : (w.val : ℝ) - w'.val = d := by rw [e, add_sub_cancel_left]
    rw [this] at hk h
    exact ⟨f,e,hk,h,h'⟩
  test := by
    intro w v s b c hb hc h hs
    change (∑ i ∈ s, (b i : ℝ)) < (w.val : ℝ) + v.val at hs
    have ht := StrictDirect.bound S E P hP w.property v.property
      (fun i hi => (hb i hi).le) (fun i hi => (hc i hi).le) h (by exact_mod_cast hs)
    refine ht.trans_eq (congrArg len (congrArg (s.sup ·) (funext fun i => ?_)))
    rw [P.dspec_tens, P.dbox_eq_inf]
    exact inf_comm ..

omit [PktPanelAPI] in
theorem dIso_trans {A : AC} [A.Tensor] {P : A.Point} {B C D : A.Bundle}
    (e : P.obj B ≅ₒ P.obj C) (f : P.obj C ≅ₒ P.obj D) (x) :
    dIso (e.trans f) x = dIso e (dIso f x) :=
  Hom.comp_dmap ..

omit [PktPanelAPI] in
theorem dIso_spec {A : AC} [A.Tensor] {P : A.Point} {B C : A.Bundle}
    (e : B ≅ᵦ C) (x) :
    dIso (P.mapIso e) (P.dspec _ x) = P.dspec _ (e.fiber.hom.dmap x) :=
  P.dmap_dspec_iso e x

theorem translated [Translation]
    (hP : P.Good (S.goodEnv E).place) (w : W) (τ : Dyad)
    {Z' D : S.A.Bundle} (e : Z' ≅ᵦ Z S.coord w.val ⊗ᵦ D) :
    ∃ i : P.obj Z' ≅ₒ P.obj (Z S.coord w.val ⊗ᵦ D),
      ∀ g d, dIso i (P.dleft _ D ((x_axis hP w).panel.pkt g d)) =
        P.dspec Z' (e.fiber.hom.dmap
          (pkt S.coord E w.val (↑(g + τ)) d ⊗ᵈ (⊤ : D.DCut))) := by
  obtain ⟨k,hk⟩ := Translation.exists_shift S.coord E w.val τ
  refine ⟨(P.mapIso e).trans (P.tensIsoMap (P.mapIso k) (.refl _)), fun g d => ?_⟩
  have h : dIso (P.mapIso k) ((x_axis hP w).panel.pkt g d) =
      P.dspec _ (pkt S.coord E w.val (↑(g + τ)) d) := by
    rw [← hk]
    exact P.dmap_dspec_iso k _
  rw [dIso_trans, P.dleft_apply, dIso_tens, h,
    ← dIso_spec e, P.dspec_tens, P.dspec_top, (dIso (.refl _)).embed.top]

variable [SlotAPI] [RFClosed]

abbrev seed {κ : Type} [Finite κ]
    {X : PacketSys S E κ} {m : PktMode} {r K : ℝ}
    {a : Herm κ ℚ} {u : Col κ}
    (hx : X.Valid m r K) (ha : m.PD a) (hu : m.Column u)
    (hP : P.Good (S.goodEnv E).place) (B : Box) (w : ℝ) :
    Seed B (x_axis hP) where
  V := axis hP (hx.law ha hu B w)
  slot := verticalSlot P (X.R a) B w
  law := (X.pre a).boxLaw_dspec hP B w
  stable {_} _ := (hx.packets (.single ha hu)).point_stable_slotCut hP B w () _
  specializes _ := ⟨_,rfl⟩
  upper c := upper (X.pre a) hP (hx.packets (.single ha hu)) w () (B := B)
    (x_panel S E c) (fun D => hx.diagonal ha hu D w _ c.property)

public theorem realize [Translation] [PktAPI] [UnaryShortening] [StrictDirect] :
    PairEntry where
  rich := by
    intro S E κ _ X m r K a u C hx ha hu P hP hC τ Z D e B w p vp vw hp hw
    have hs := supply hP
    let c : W := ⟨C,hC⟩
    obtain ⟨i,hi⟩ := translated hP c τ e
    let T := seed hx ha hu hP B w
    simp only [P.dspec_tens, P.dspec_top]
    refine T.rich hs c i p (fun g d => ?_) vw (fun g d => ?_) hw
    · rw [vp, P.dspec_tens, P.dspec_top]; rfl
    · rw [hp, hi, P.dspec_tens, P.dspec_top]; rfl

end OAI.NumberTheory.BSD.C07.PairInput
