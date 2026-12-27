module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SunStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchZoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portage

/-!
# Recovering over the reals

Recover a morphism of real VP from compatible hard precision data.
See `Echo`. For each slot step, compatible data are carried
through echoes of hard arrows in gauges (`Gleam`). Thus an
assignment of hard arrows of bead slots across all windows
gives an arrow in real VP at the hub, realizing correctly at any
other window (`Rill.shine`).

Use the simultaneous zoom window; the increment there suffices to
obtain genuine recovery by a convergent series. Then one can check
agreement on all other windows by taking a step from this one.

We apply this to the Betti row operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 P3.Vol _root_.CategoryTheory CategoryTheory Arch _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} (W : WX C)

/-! ## Zoom window -/

abbrev zoom : WX C where
  α := W.α × ℕ
  I := W.I
  b := W.b.zoom
  B i := W.B i.1
  allows _ := W.allows _

abbrev climb : W.Step W.zoom :=
  ⟨Prod.fst,.refl _,fun _ => .refl _,W.b.zoom_lin⟩

lemma radiant_zoom : W.zoom.Radiant zoomN :=
  ⟨W.b.light_zoom,fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one,W.b.zoom_N⟩

abbrev tick : W.zoom.Step W.zoom :=
  ⟨nextIndex,.refl _,fun _ => .refl _,W.b.zoom_next⟩

lemma climb_tick : W.climb.trans W.tick = W.climb := rfl

lemma tick_le (i) : zoomN i ≤ zoomN (W.tick.r i) := by
  change (i.2 : ℝ) + 1 ≤ ((i.2+1 : ℕ):ℝ) + 1
  gcongr
  simp

variable {W} {V : WX C} {M : V.α → ℝ}

lemma Radiant.ceil (h : V.Radiant M) : ExpLin V.b.u (fun i => (⌈M i⌉₊ : ℝ)) := by
  refine (h.bound.add (.const _ 1)).of_le (fun i => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (h.nn i)).le.trans (le_abs_self _)

abbrev Step.afterClimb (s : W.Step V) (h : V.Radiant M) : W.zoom.Step V :=
  ⟨fun i => (s.r i, ⌈M i⌉₊), s.e, s.sub,
    W.b.linLe_zoom _ h.light s.linLe.lin h.ceil⟩

lemma Step.climb_after (s : W.Step V) (h : V.Radiant M) :
    W.climb.trans (s.afterClimb h) = s := rfl

lemma Step.afterClimb_le (s : W.Step V) (h : V.Radiant M) (i) :
    M i ≤ zoomN ((s.afterClimb h).r i) :=
  (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

local notation "AQ" => Glass.rat C.R

variable {a b : W.vpG (Glass.rat C.R)}

abbrev Step.Raised (s : W.Step V) (a b : W.vpG AQ) :=
  V.RayHom ((s.pullG AQ).obj a) ((s.pullG AQ).obj b)

section
variable {D : Type*} [Category D] [Preadditive D] [CostCat D]
  {I : Type} {x : D}

-- Wrapper keeps the definitional comparisons away from projection reduction in build.
private structure Same (A : Arch x I) {P Q : A.Virtual} (f g : P ⟶ Q) : Prop where
  eq : A.build.map f = A.build.map g

private lemma equal {A : Arch x I} {P Q : A.Virtual} {f g : P ⟶ Q}
    (h : Same A.zoom (A.expand.v.map f) (A.expand.v.map g)) :
    f = g := expand_detect h.eq

private lemma recover_v {A : Arch x I} {P Q : A.Virtual} (ha : A.Recoverable)
    (f : A.expand.v.obj P ⟶ A.expand.v.obj Q)
    (h : Same A.zoom (A.advance.v.map f) f) :
    ∃ g, Same A.zoom (A.expand.v.map g) f :=
  (ha.virtual f h.eq).imp fun _ e => ⟨e⟩

private lemma zoom_same {a b : W.zoom.vpG AQ} (f g : W.zoom.RayHom a b) :
    W.zoom.portray zoomN f = W.zoom.portray zoomN g ↔
      Same (W.zoom.arch.atPrec zoomN) f g := ⟨fun h => ⟨h⟩,Same.eq⟩
end

/-- Test equality after zoom. -/
lemma climb_inj {f g : W.RayHom a b}
    (h : W.zoom.portray zoomN (W.climb.pullReal f) =
      W.zoom.portray zoomN (W.climb.pullReal g)) : f = g :=
  equal (A := W.arch) ((zoom_same (W.climb.pullReal f) (W.climb.pullReal g)).mp h)

lemma recover (light : W.b.Light) (f : W.climb.Raised a b)
    (h : W.zoom.portray zoomN (W.tick.pullReal f) = W.zoom.portray zoomN f) :
    ∃ g : W.RayHom a b, W.zoom.portray zoomN (W.climb.pullReal g) =
      W.zoom.portray zoomN f := by
  have k : W.arch.Recoverable := ⟨light, fun _ => C.R.realSupport_closed _⟩
  obtain ⟨g,hg⟩ := recover_v (P := W.toReal.obj a) (Q := W.toReal.obj b) k f
    ((zoom_same (W.tick.pullReal f) f).mp h)
  exact ⟨g,(zoom_same _ _).mpr hg⟩

/-- Compatible data over all precisions and windows receiving a
fixed step. `reports` specifies a real VP arrow modulo portrayal,
naturally under these steps. -/
structure Echo (W : WX C) (a b : W.vpG AQ) where
  reports {V : _} (s : W.Step V) {M : _} (h : V.Radiant M) (f : s.Raised a b) : Prop
  exists_report {V : _} (s : W.Step V) {M : _} (h : V.Radiant M) :
    ∃ f, reports s h f
  unique {V : _} {s : W.Step V} {M : _} {h : V.Radiant M} {f : _} (hf : reports s h f) (g : _) :
    reports s h g ↔ V.portray M f = V.portray M g
  next {V : _} {s : W.Step V} {M : _} {h : V.Radiant M} {f : _} (hf : reports s h f)
    {U : _} (t : V.Step U) {L : _} (k : U.Radiant L) (le : ∀ i, L i ≤ M (t.r i)) :
    reports (s.trans t) k (t.pullReal f)

namespace Echo

variable (e : Echo W a b)

def Heard (g : W.RayHom a b) : Prop :=
  ∀ {V : _} (s : W.Step V) {M : _} (h : V.Radiant M), e.reports s h (s.pullReal g)

lemma heard_of_zoom {g : W.RayHom a b}
    (h : e.reports W.climb W.radiant_zoom (W.climb.pullReal g)) :
    e.Heard g :=
  fun s _ k => e.next h (s.afterClimb k) k (s.afterClimb_le k)

lemma exists_unique (light : W.b.Light) : ∃! g, e.Heard g := by
  obtain ⟨f,hf⟩ := e.exists_report W.climb W.radiant_zoom
  have k := e.next hf W.tick W.radiant_zoom W.tick_le
  obtain ⟨g,hg⟩ := recover light f ((e.unique hf _).mp k).symm
  have h := (e.unique hf _).mpr hg.symm
  exact ⟨g,e.heard_of_zoom h,fun _ hu => climb_inj ((e.unique (hu W.climb W.radiant_zoom) _).mp h)⟩

def sound (light : W.b.Light) : W.RayHom a b :=
  (e.exists_unique light).exists.choose

lemma heard (light : W.b.Light) : e.Heard (e.sound light) :=
  (e.exists_unique light).exists.choose_spec

end Echo

/-! ## One bead at hard precision -/

open Bead LegTwist

abbrev foilWord (W : WX C) (r : W.I) (x : Wrd Unit) (_i : W.α) :=
  x.reaxis fun _ => r

abbrev Radiant.strip (h : V.Radiant M) (r : V.I) (s : Spec) (τ : ℕ) :=
  [V.beadCut h.light r s τ]

abbrev Radiant.pearl (h : V.Radiant M) (r : V.I) (s : Spec) (τ : ℕ) (x : Wrd Unit) :=
  V.stone M (h.strip r s τ) (V.foilWord r x)

namespace Step

variable {N : W.α → ℝ}
variable (t : W.Step V) (k : W.Radiant N) (h : V.Radiant M)
  (le : ∀ i, M i ≤ N (t.r i)) (r : W.I) (s : Spec) (τ : ℕ)

abbrev beadVault (x : Wrd Unit) :=
  t.bead_vault k.light h.light r s τ x

abbrev pearlTxn (le : ∀ i, M i ≤ N (t.r i)) (x : Wrd Unit) :
    Txn (Obj.change (t.precPass le).p) t.tm (k.pearl r s τ x) (h.pearl (t.e r) s τ x) :=
  (t.beadVault k h r s τ x).hard _

include le in
lemma horizon_strip :
    t.Horizon N M (k.strip r s τ) (h.strip (t.e r) s τ) r :=
  t.bead_horizon k h le r s τ (List.mem_singleton_self _) (List.mem_singleton_self _)

end Step

/-- Compatible family of hard bead arrows. -/
structure Rill (C : Context) (s : Spec) (τ : ℕ) (x y : Wrd Unit) where
  hard {V : WX C} {M : _} (h : V.Radiant M) (r : V.I) :
    h.pearl r s τ x ⟶ h.pearl r s τ y
  natural {W V : WX C} {N : _} {M : _} (t : Step W V) (k : W.Radiant N) (h : V.Radiant M)
    (le : ∀ i, M i ≤ N (t.r i)) (r : W.I) :
    (t.pearlTxn k h r s τ le x).NatRel (t.pearlTxn k h r s τ le y)
      (hard k r) (hard h (t.e r))

/-! ### Step-compatible gauges -/

abbrev keel (C : Context) (s : Spec) (τ : ℕ) (x : Wrd Unit) : (hub C).vpG (Glass.rat C.R) :=
  ((Glass.rat C.R).pushVP (hub C)).obj ((family C s).word x τ 0)

namespace Step

variable {N : W.α → ℝ} (u : (hub C).Step W) (k : W.Radiant N)
variable (s : Spec) (τ : ℕ) (x : Wrd Unit)

lemma keelMatch :
    u.MatchBox ((Bead.tray C s x τ).box (hubBase C 0)) (W.beadBox k.light (u.e ()) s x τ) := by
  rw [tray_eq, show hubBase C 0 = _ from (hub C).beadBase_zero (hub_light C) ()]
  exact u.match_beadBox ..

def keelGauge : W.Gem (k.strip (u.e ()) s τ) (W.foilWord (u.e ()) x) (base W.ref)
    ((u.pullG AQ).obj (keel C s τ x)) :=
  u.hopRep (hub_blank ..) (W.beadTray_blankG k.light (u.e ()) s x τ W.loose_rat)
    (u.keelMatch k s τ x) (hubRep C s x τ 0 rfl)

lemma keelGauge_canonical (r : W.I) :
    (W.beadStep k.light r).keelGauge k s τ x =
      W.beadBoxRep k.light r s x τ W.loose_rat := rfl

lemma keelGauge_trans (t : W.Step V) (h : V.Radiant M) :
    (t.beadVault k h (u.e ()) s τ x).gem t.tm_base (u.keelGauge k s τ x) =
      (u.trans t).keelGauge h s τ x :=
  u.stepRep_trans t ((hub_blank ..).push AQ)
    (t.beadVault k h (u.e ()) s τ x).src (t.beadVault k h (u.e ()) s τ x).tgt
    (u.keelMatch k s τ x) (t.match_beadBox ..)
    (Box.moreRep (g := .clear _) _ AQ (hubRep C s x τ 0 rfl))

end Step

namespace Rill

variable {s : Spec} {τ : ℕ} {x y : Wrd Unit} (z : Rill C s τ x y)

def echo : Echo (hub C) (keel C s τ x) (keel C s τ y) where
  reports u _ h := Shine _ (u.keelGauge h s τ x) (u.keelGauge h s τ y) (z.hard h (u.e ()))
  exists_report _ _ _ := Gleam.exists_real ..
  unique hf _ := ⟨Gleam.unique hf, Gleam.replace hf⟩
  next {_} {u} {_} {k} {_} hf _ t _ h le :=
    (t.beadVault k h (u.e ()) s τ x).shine (t.beadVault k h (u.e ()) s τ y)
      (t.precPass le) t.tm_base
      (u.keelGauge_trans k s τ x t h) (u.keelGauge_trans k s τ y t h)
      (z.natural t k h le (u.e ())) hf

def sound : (hub C).RayHom (keel C s τ x) (keel C s τ y) :=
  z.echo.sound (hub_light C)

end Rill

abbrev Radiant.jewel (h : V.Radiant M) (r : V.I) (s : Spec) (τ : ℕ) (x : Wrd Unit) :
    V.Gem (h.strip r s τ) (V.foilWord r x) (base V.ref)
      (V.beadVP h.light r s x AQ τ) :=
  V.beadBoxRep h.light r s x τ V.loose_rat

lemma Rill.shine {s : Spec} {τ : ℕ} {x y : Wrd Unit} (z : Rill C s τ x y)
    (h : V.Radiant M) (r : V.I) :
    Shine M (h.jewel r s τ x) (h.jewel r s τ y) (z.hard h r)
      ((V.beadStep h.light r).pullReal z.sound) :=
  z.echo.heard (hub_light C) (V.beadStep h.light r) h

/-! ## Columns in a hard bead -/

section
open SharedCat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma column_square
    {D : Type*} [Category* D] [Preadditive D] {X Y X' Y' : D}
    {r : ι → (X ⟶ Y)} {c : ι → (Y ⟶ X)} {r' : ι → (X' ⟶ Y')} {c' : ι → (Y' ⟶ X')}
    (h : BiChart r c) (h' : BiChart r' c')
    (a : X ⟶ X') (b : Y ⟶ Y') (e : ∀ i, r i ≫ b = a ≫ r' i)
    (i : ι) : c i ≫ a = b ≫ c' i := by
  rw [h.isChart.unique h, h'.isChart.unique h']
  exact h.isChart.col_natural h'.isChart a b (fun i => (e i).symm) i

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]

lemma column_nat {X Y : Sh I T D} {X' Y' : Sh J U E}
    {F : D ⥤ E} [F.Additive] {τ : TMap T U}
    {a : Txn F τ X X'} {b : Txn F τ Y Y'}
    {r : ι → (X ⟶ Y)} {r' : ι → (X' ⟶ Y')}
    (h : IsChart r) (h' : IsChart r')
    (e : ∀ i, a.NatRel b (r i) (r' i)) (i : ι) :
    b.NatRel a (h.col i) (h'.col i) :=
  fun d => column_square
    (h.bi.map (sectionsFunctor I T D ⋙ (evaluation _ _).obj d ⋙ F))
    (h'.bi.map (sectionsFunctor J U E ⋙ (evaluation _ _).obj (τ d)))
    _ _ (fun j => e j d) i
end

/-! ## The real comparison -/

variable (C) (s : Spec) (τ : ℕ)

/-- Betti row. -/
def sluice (A : Primary) (i : A.obj.ι) : Rill C s τ (plus A s.hi) 1 where
  hard {V} _ h r := V.bar _ (h.strip r s τ) r A (fun _ => s.hi) i
  natural t k h le r :=
    t.hard_bar (t.precPass le) A i k.light h.light (.const ..) (.const ..)
      (t.beadVault k h r s τ (plus A s.hi)) (t.beadVault k h r s τ 1)
      (t.horizon_strip k h le r s τ)

/-- Inverse column. -/
def current (A : Primary) (i : A.obj.ι) : Rill C s τ 1 (plus A s.hi) where
  hard h r := (h.chart r s τ A).col i
  natural t k h le r :=
    column_nat (k.chart r s τ A) (h.chart (t.e r) s τ A)
      (fun j => (sluice C s τ A j).natural t k h le r) i

/-- Sector integer action. -/
def ripple (φ : LocallyConstant ArchSector ℤ) : Rill C s τ 1 1 where
  hard {V} _ h r := V.zone _ (h.strip r s τ) r φ
  natural t k h le r :=
    t.hard_zone (t.precPass le) φ (t.beadVault k h r s τ 1)
      (t.horizon_strip k h le r s τ)

/-! ## Reading equations at the zoom

A little calculus that allows transferring (additive) identities
from hard sheaf arrows, through sections at a common degree, to the
real gauges we recovered. All we need is a gauge on the rational
section with target the pulled VP object.
-/

variable {C} {d : W.zoom.T}

abbrev resonance (W : WX C) : W.zoom.α → ℝ := zoomN

lemma resonant (W : WX C) : W.zoom.Radiant W.resonance := W.radiant_zoom

variable {ps qs rs : List (SharedCat.Cut W.zoom.T)}
  {x y w : W.zoom.α → Wrd W.zoom.I} {e : W.vpG (Glass.rat C.R)}

/-- A gauge in the zoom window. -/
abbrev Treble (W : WX C) (d : W.zoom.T) (ps x a) :=
  W.zoom.Gem ps x d ((W.climb.pullG (Glass.rat C.R)).obj a)

abbrev Chord (W : WX C) (ps qs x y) :=
  W.zoom.stone W.resonance ps x ⟶ W.zoom.stone W.resonance qs y

/-- Reading a stone arrow on a treble. -/
def Glint (u : W.Treble d ps x a) (v : W.Treble d qs y b)
    (i : W.Chord ps qs x y) (f : W.RayHom a b) : Prop :=
  Gleam W.resonance u v ((Γmap i).app d) (W.climb.pullReal f)

lemma Step.pullReal_add (t : W.Step V) (f g : W.RayHom a b) :
    t.pullReal (f + g) = t.pullReal f + t.pullReal g := rfl

namespace Glint

variable {u : W.Treble d ps x a} {v : W.Treble d qs y b} {z : W.Treble d rs w e}
  {i i' : W.Chord ps qs x y} {f f' : W.RayHom a b}

lemma gleam (h : Glint u v i f) :
    Gleam W.resonance u v ((Γmap i).app d) (W.climb.pullReal f) := h

lemma id : Glint u u (𝟙 _) (𝟙 _) := by
  rw [Glint, Γmap_id, NatTrans.id_app]
  exact Gleam.id

lemma zero : Glint u v 0 0 := by
  rw [Glint, Γmap_zero, NatTrans.app_zero]
  exact Gleam.zero

lemma comp {j : W.Chord qs rs y w} {g : W.RayHom b e}
    (h : Glint u v i f) (k : Glint v z j g) : Glint u z (i ≫ j) (f ≫ g) := by
  rw [Glint, Γmap_comp, NatTrans.comp_app, Step.pullReal_comp]
  exact h.gleam.comp k.gleam

lemma add (h : Glint u v i f) (k : Glint u v i' f') :
    Glint u v (i+i') (f+f') := by
  rw [Glint, Γmap_add, NatTrans.app_add, Step.pullReal_add]
  exact h.gleam.add k.gleam

lemma pushed
    (g : W.zoom.stage AQ ps x ⟶ W.zoom.stage AQ qs y) (h : a ⟶ b)
    (k : u.Rel v ((Γmap g).app d) ((W.climb.pullG _).map h)) :
    Glint u v ((W.zoom.shPrec W.resonance).map g) (W.toReal.map h) := by
  rw [Glint, Step.pullReal_map]
  exact Gleam.pushed _ g k

lemma neg_id : Glint u u (-𝟙 _) (-𝟙 _) := by
  have : (W.zoom.shPrec W.resonance).Additive := by rw [shPrec_def]; infer_instance
  have h := pushed (u := u) (v := u) (-𝟙 (W.zoom.stage AQ ps x)) (-𝟙 a) (by
    rw [show Γmap (-𝟙 (W.zoom.stage AQ ps x)) = -Γmap (𝟙 (W.zoom.stage AQ ps x)) from
      (sectionsFunctor _ _ _).map_neg,
      Γmap_id, NatTrans.app_neg, NatTrans.id_app, Functor.map_neg, CategoryTheory.Functor.map_id]
    exact (RepBy.Rel.id _).neg)
  rw [Functor.map_neg, Functor.map_neg, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at h
  exact h

lemma neg (h : Glint u v i f) : Glint u v (-i) (-f) := by
  have k := h.comp neg_id
  rw [Preadditive.comp_neg, Preadditive.comp_neg, Category.comp_id, Category.comp_id] at k
  exact k

lemma nsmul (h : Glint u v i f) (n : ℕ) : Glint u v (n • i) (n • f) := by
  induction n with
  | zero => simp only [zero_smul]; exact zero
  | succ _ ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

lemma zsmul (h : Glint u v i f) (n : ℤ) : Glint u v (n • i) (n • f) := by
  cases n
  · simp only [Int.ofNat_eq_natCast, natCast_zsmul]
    exact h.nsmul _
  · rw [Int.negSucc_eq, ← Nat.cast_succ, neg_smul, neg_smul, natCast_zsmul, natCast_zsmul]
    exact (h.nsmul _).neg

lemma sum {ι : Type*} [Fintype ι] {j : ι → (W.Chord ps qs x y)} {g : ι → (W.RayHom a b)}
    (h : ∀ a, Glint u v (j a) (g a)) : Glint u v (∑ a, j a) (∑ a, g a) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert a s hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm]
    exact (h _).add ih

lemma eq (h : Glint u v i f) (k : Glint u v i' f') (e : i = i') : f = f' := by
  subst i'
  exact climb_inj (h.gleam.unique k.gleam)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ι → (W.Chord ps qs x y)} {c : ι → (W.Chord qs ps y x)}
variable {r' : ι → (W.RayHom a b)} {c' : ι → (W.RayHom b a)}

lemma bi (hr : ∀ a, Glint u v (r a) (r' a)) (hc : ∀ a, Glint v u (c a) (c' a)) (h : BiChart r c) :
    BiChart r' c' where
  col_row i j := ((hc i).comp (hr j)).eq (by split; exact id; exact zero) (h.col_row i j)
  sum := (sum fun a => (hr a).comp (hc a)).eq id h.sum

end Glint

variable (C)

abbrev octave (x : Wrd Unit) :
    (hub C).Treble (base (hub C).zoom.ref) ((hub C).resonant.strip () s τ)
      ((hub C).zoom.foilWord () x) (keel C s τ x) :=
  (hub C).resonant.jewel () s τ x

lemma Rill.glint {s : Spec} {τ : ℕ} {C : Context} {x y : Wrd Unit} (z : Rill C s τ x y) :
    Glint (octave C s τ x) (octave C s τ y) (z.hard (hub C).resonant ()) z.sound :=
  z.shine (hub C).resonant ()

lemma sluice_chart (A : Primary) :
    BiChart (fun i => (sluice C s τ A i).sound) (fun i => (current C s τ A i).sound) :=
  Glint.bi (fun i => (sluice C s τ A i).glint) (fun i => (current C s τ A i).glint)
    ((hub C).resonant.chart () s τ A).bi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
