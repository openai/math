module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Lamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch

/-!
# Joint bounds for absolute projectors

Integral marking is stable through any required repetitions or
specializations of a window. This gives the two uniformity properties:
raw locality and a joint bound, over **all** zones. In particular we
can assemble integral tile projectors when their cell counts fit.

Also, notation for sampled sections (any coefficients) and
transfer through transactions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits Filter Log

variable {C : Context} {W V : WX C}

universe h

/-- Scenes with coefficients represented in P. -/
abbrev Scene (W : WX C) (P : Type*) [Category.{h} P] [Preadditive P] :=
  Sh W.I W.T (Obj P)

abbrev Night (W : WX C) := Scene W W.vp

section
variable {P Q : Type*} [Category.{h} P] [Preadditive P] [Category.{h} Q] [Preadditive Q]
    {X Y : Scene W P} {d b : W.T} {R S : P}

/-- Snap a scene at sections represented in P. -/
abbrev Snap (X : Scene W P) (d : W.T) (R : P) :=
  RepBy ((Γ X).obj d) R

namespace Snap
variable (r : Snap X d R)

/-- Capture natural transformations in the sampled slice. -/
def photo (s : Snap Y d S) (f : X ⟶ Y) : R ⟶ S :=
  r.send s ((Γmap f).app d)

lemma photo_id : r.photo r (𝟙 _) = 𝟙 _ := by simp [photo]

lemma photo_comp {Z} {T : P} (s : Snap Y d S) (t : Snap Z d T) (f : X ⟶ Y) (g : Y ⟶ Z) :
    r.photo t (f ≫ g) = r.photo s f ≫ s.photo t g := by
  rw [photo,Γmap_comp]
  exact RepBy.send_comp ..

lemma photo_sub (s : Snap Y d S) (f g : X ⟶ Y) :
    r.photo s (f-g) = r.photo s f - r.photo s g := by
  rw [eq_sub_iff_add_eq,photo,photo,photo,← RepBy.send_add,← NatTrans.app_add,
    ← Γmap_add,sub_add_cancel]

lemma photo_sum (s : Snap Y d S) {ι : Type*} (a : Finset ι) (f : ι → (X ⟶ Y)) :
    r.photo s (∑ j ∈ a, f j) = ∑ j ∈ a, r.photo s (f j) := by
  classical
  unfold photo
  induction a using Finset.induction_on with
  | empty => simp
  | @insert j a hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,Γmap_add,NatTrans.app_add,RepBy.send_add,ih]

variable {X' Y' : Scene V Q} {τ : TMap W.T V.T} {F : P ⥤ Q} [F.Additive]
    (G : Txn (Obj.change F) τ X X')

/-- Snap a transaction. -/
def travel : Snap X' (τ d) (F.obj R) :=
  (r.change F).pre (G.app d).symm

lemma travel_hom :
    (r.change F).send (r.travel G) (G.app d).hom = 𝟙 _ :=
  (RepBy.Rel.symm (i := Iso.refl (F.obj R))
    ((r.change F).rel_pre (G.app d).symm)).send

lemma travel_send (H : Txn (Obj.change F) τ Y Y') (s : Snap Y b S)
    {f : (Γ X).obj d ⟶ (Γ Y).obj b} {g : (Γ X').obj (τ d) ⟶ (Γ Y').obj (τ b)}
    (h : (Obj.change F).map f ≫ (H.app b).hom = (G.app d).hom ≫ g) :
    (r.travel G).send (s.travel H) g = F.map (r.send s f) := by
  rw [← RepBy.send_inj (r.change F) (s.travel H),
    RepBy.send_comp _ (s.change F),RepBy.send_comp _ (r.travel G),travel_hom,
    travel_hom,Category.id_comp,Category.comp_id,RepBy.change_send] at h
  exact h.symm

lemma travel_photo (H : Txn (Obj.change F) τ Y Y') (s : Snap Y d S)
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : G.NatRel H f g) :
    (r.travel G).photo (s.travel H) g = F.map (r.photo s f) :=
  r.travel_send G H s (h d)

end Snap
end

def axis (w : W.α → Wrd W.I) (x : W.I) (a : Marker W.b.u) : W.Tray :=
  ⟨w,[a.atCut x]⟩

lemma axis_blank {w : W.α → Wrd W.I} (hw : W.Valid w) (x : W.I) (a : Marker W.b.u) :
    (axis w x a).Blank := by
  have h : W.Rooted false [(a.atCut x)] [x] := Rooted.mark (.pin _)
  exact (W.loose_ord _).blankG hw h.forest

/-- The needed class of trays for joint bounds. -/
inductive Bright : W.Tray → W.I → Prop
 | axis {w} (hw : W.Valid w) (x : W.I) (a : Marker W.b.u) : Bright (axis w x a) x
 | crossing (e : Crossing W) {w} (hw : W.Valid w) (a : Marker W.b.u)
     {x : W.I} (hx : x = e.x ∨ x = e.y) : Bright (e.trayAt w a) x

namespace Bright
variable {t : W.Tray} {x : W.I} (h : Bright t x)
include h

lemma blank : t.Blank := by
  cases h with
  | axis hw x a => exact axis_blank hw x a
  | crossing e hw a _ => exact e.blank_at hw a

lemma crt : MarkCRT t.slot := (palette h.blank).crt

lemma marked : Marked t.slot x := by
  cases h with
  | axis hw x a => exact ⟨a,QSlot.killed _ List.mem_cons_self⟩
  | crossing e hw a hx =>
    rcases hx with rfl|rfl
    · exact (e.gleam hw a).xmark
    · exact (e.gleam hw a).ymark

lemma step (s : W.Step V) :
    ∃ t' : V.Tray, Bright t' (s.e x) ∧ s.MatchTray t t' := by
  cases h with
  | axis hw x a =>
    exact ⟨_,.axis (s.valid hw) _ (a.reindex s.r s.linLe.lin),
      rfl,List.Perm.of_eq (congrArg (fun p => [p]) (a.tm s _))⟩
  | crossing e hw a hx =>
    exact ⟨_,.crossing (e.step s) (s.valid hw) _ (hx.imp (congrArg _) (congrArg _)),
      e.match_at s rfl a⟩

end Bright

variable {t : W.Tray} {X : Night W} {d : W.T} {R : W.vp} {x y : W.I}

/-- Joint locality and boundedness. -/
structure Flickers (X : Night W) (x : W.I) : Prop where
  spot {d : _} {R : _} (r : Snap X d R) {U U' : W.α → Zone} {i} (h : U i = U' i) :
    (r.photo r (paint X x U)).raw i = (r.photo r (paint X x U')).raw i
  joint {d : _} {R : _} (r : Snap X d R) {β : Type} (i : β → W.α) (U : β → Zone) :
    ∃ f : (VP.reindex i).obj R ⟶ (VP.reindex i).obj R, ∀ j,
      f.raw j = (r.photo r (paint X x (fun _ => U j))).raw (i j)

namespace Bright
variable (h : Bright t x) (r : Snap t.slot d R)
include h r

private lemma change (s : W.Step V) :
    ∃ t' : V.Tray, Bright t' (s.e x) ∧
      ∃ r' : Snap t'.slot (s.tm d) (s.pull.obj R), ∀ U j,
        (r.photo r (paint t.slot x U)).raw (s.r j) =
          (r'.photo r' (paint t'.slot (s.e x) (U ∘ s.r))).raw j := by
  obtain ⟨t',k,m⟩ := h.step s
  let G := s.slotTxnG h.blank k.blank m
  refine ⟨t',k,r.travel G,fun U j => ?_⟩
  rw [r.travel_photo G G r (h.crt.txn k.crt h.marked k.marked (s.sync _) G _)]
  rfl

private lemma spot {U V : W.α → Zone} {i} (e : U i = V i) :
    (r.photo r (paint t.slot x U)).raw i =
      (r.photo r (paint t.slot x V)).raw i := by
  let s := W.spotStep i
  obtain ⟨_,_,_,q⟩ := h.change r s
  exact (q U ()).trans (by rw [show U ∘ s.r = V ∘ s.r from funext fun _ => e, ← q]; rfl)

omit r

lemma flickers : Flickers t.slot x where
  spot r _ _ _ e := h.spot r e
  joint r _ i U := by
    let s := W.pullStep i _ .rfl
    obtain ⟨t',k,r',q⟩ := h.change r s
    exact ⟨r'.photo r' (paint t'.slot (s.e x) U),
      fun j => (q (fun _ => U j) j).trans (k.spot r' (V := U) rfl) |>.symm⟩

end Bright

namespace Flickers

lemma rectangles (hx : Flickers X x) (hy : Flickers X y) (r : Snap X d R)
    {β : Type} (i : β → W.α) (U V : β → Zone) :
    ∃ f : (VP.reindex i).obj R ⟶ (VP.reindex i).obj R, ∀ j,
      f.raw j = (r.photo r (magnify X x y (fun _ => U j) (fun _ => V j))).raw (i j) := by
  obtain ⟨p,xp⟩ := hx.joint r i U
  obtain ⟨q,yq⟩ := hy.joint r i V
  exact ⟨q ≫ p,fun j => by rw [magnify,r.photo_comp r,VP.Hom.raw_comp,xp,yq]; rfl⟩

/-- Assembly of tile operations when their cells fit. -/
lemma assemble (hx : Flickers X x) (hy : Flickers X y) (r : Snap X d R)
    (a : W.α → Tile) (s : ∀ i, Set (a i).Cell)
    (fit : Bound.ScaledModerate W.b.v W.b.T (fun i => Fintype.card (a i).Cell)) :
    ∃ f : R ⟶ R, ∀ i,
      f.raw i = (r.photo r (flame X x y (a i) (s i))).raw i := by
  classical
  let β (i : W.α) := { c // c ∈ s i }
  have h : W.b.Batch β := fit.of_le' (fun i => by
    rw [abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_le]
    exact Fintype.card_subtype_le _)
  obtain ⟨p,hp⟩ := hx.rectangles hy r (Sigma.fst (β := β))
    (fun j => (a j.1).zone j.2.val.1) (fun j => (a j.1).zone j.2.val.2)
  refine ⟨(VP.adj h).sum p,fun i => ?_⟩
  rw [VP.adj_sum_raw,flame,r.photo_sum,VP.Hom.raw_sum,
    Finset.sum_subtype (p := (· ∈ s i)) _ (by simp)]
  exact Finset.sum_congr rfl (fun c _ => hp ⟨i,c⟩)

end Flickers

/-! ## Reading mappings through the float -/

section
variable {D E : Type*} [Category* D] [Category* E]
    {A B Z : D}

/-- Arrow factors through its first argument. -/
def Divides (f : A ⟶ Z) (g : A ⟶ B) : Prop := ∃ h, f ≫ h = g

namespace Divides
variable {f : A ⟶ Z} {g g' : A ⟶ B}

lemma map (h : Divides f g) (F : D ⥤ E) : Divides (F.map f) (F.map g) := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,(F.map_comp ..).symm⟩

lemma post (h : Divides f g) {T} (u : B ⟶ T) : Divides f (g ≫ u) := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,(Category.assoc ..).symm⟩

variable [Preadditive D]

lemma zero : Divides f (0 : A ⟶ B) := ⟨0,comp_zero⟩

lemma add (h : Divides f g) (k : Divides f g') : Divides f (g + g') := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  exact ⟨_,Preadditive.comp_add ..⟩

lemma sum {ι : Type*} {q : ι → (A ⟶ B)} (s : Finset ι)
    (h : ∀ j ∈ s, Divides f (q j)) : Divides f (∑ j ∈ s, q j) :=
  Finset.sum_induction _ (Divides f) (fun _ _ => add) zero h

lemma smul [Linear ℝ D] (h : Divides f g) (c : ℝ) : Divides f (c • g) := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,Linear.comp_smul ..⟩

/-- If g kills the image of i, postcomposing with g is the
same up to inserting a residual. -/
lemma residual {S T : D} (i : S ⟶ T) (j : T ⟶ S)
    (v : A ⟶ T)
    (h : Divides f (v ≫ (𝟙 _ - j ≫ i)))
    {a : T ⟶ B} (k : i ≫ a = 0) :
    Divides f (v ≫ a) := by
  have z := h.post a
  rwa [Category.assoc,Preadditive.sub_comp,Category.assoc,k,comp_zero,sub_zero,
    Category.id_comp] at z

end Divides
end

open scoped Cut

variable {Y : Night W} {b : W.T} {S T Z : W.vp}

def Float.send {q : Cut W.T} (u : Float X d q Z) (r : Snap X d R) :=
  r.send (.refl _) u.δ

lemma Float.divides {q : Cut W.T} (u : Float X d q Z)
    (r : Snap X d R) {L : Obj W.vp} (t : RepBy L T)
    {f : (Γ X).obj d ⟶ L}
    (h : ∀ ⦃K⦄ (x : K ⟶ (Γ X).obj d), Behind X q x → x ≫ f = 0) :
    Divides (u.send r) (r.send t f) := by
  obtain ⟨_,rfl⟩ := u.factors r.represented t.represented f h
  exact ⟨_,(RepBy.send_comp ..).symm⟩

namespace Lamp

variable {m : X ⟶ Y} {e : Crossing W}
    (h : Lamp e m)
    {v l p q : Cut W.S} {a : Tile} {c : Set a.Cell}
    (u : Float X d (e.seamCut v) Z)
    (r : Snap X d R) (s : Snap X b S) (t : Snap Y b T)
    (inc : d ⟶ b)

include h

lemma dark (sum : q + v = e.line) (off : Blind a c q) :
    Divides (u.send r)
      (r.send s ((Γ X).map inc) ≫ s.photo t m ≫ t.photo t (flame Y e.x e.y a c)) := by
  rw [Snap.photo,Snap.photo,← RepBy.send_comp,← RepBy.send_comp]
  exact u.divides r t (fun _ _ hx => h.blind hx sum off inc)

variable {f : Cut W.P} (pay : d + e.pay f ≤ b)
    (key : Shows e a c v l p f)

include pay key

lemma exposed {j : T ⟶ T} (k : s.photo t m ≫ j = 0) :
    Divides (u.send r)
      (r.send s ((Γ X).map inc) ≫ s.photo t m ≫ t.photo t (flame Y e.x e.y a c) ≫ j) := by
  have z : (Γmap m).app b ≫ t.back t j = 0 := (s.send_inj t).mp (by
    rw [s.send_comp t, t.send_back, s.send_zero]; exact k)
  rw [← t.send_back t j]
  simp only [Snap.photo,← RepBy.send_comp]
  refine u.divides r t (fun _ x hx => ?_)
  obtain ⟨_,_,e⟩ := h.lifts key hx inc pay
  rw [← Category.assoc (NatTrans.app ..),← Category.assoc ((Γ X).map inc),
    ← Category.assoc,e,Category.assoc,z,comp_zero]

end Lamp

lemma post_snap {m : X ⟶ Y} (p : Crossing.Post d m) (r : Snap X d R) :
    ∃ T, ∃ t : Snap Y d T, IsSplitMono (r.photo t m) :=
  let ⟨_,⟨t⟩⟩ := RepBy.exists_repBy p.repr
  let _ := p.split
  ⟨_,t, by unfold Snap.photo; infer_instance⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
