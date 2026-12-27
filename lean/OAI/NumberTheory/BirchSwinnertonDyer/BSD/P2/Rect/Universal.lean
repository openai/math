module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Landing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Patch

/-!
Global kernel: independent of choice of window. The predicate
`Valid` says a projector on old sections computes the global kernel
in tests. Valid summands nest.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc SharedCat
attribute [local instance 2000] Preorder.smallCategory

open Stage _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d e : Stage}
variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]
variable {F : SensorSystem R C} {rk : Rank R}

variable {W : Bench r L M F d e}

namespace Bench

open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable (W)
variable {B T U V Z : Twist A Pole Seam}

abbrev Page (d : Stage) (r : Pole) (U : Twist A Pole Seam) := (d.page A r).Good U

def nick (U : Twist A Pole Seam) (i : A) (x : Tick) := U - Twist.unary i x.pole

theorem nick_live (U : Twist A Pole Seam) (i : A) (x : Tick) :
    (nick U i x).live r ⊆ U.live r ∪ {i} :=
  (Twist.live_sub_subset ..).trans (Set.union_subset_union_right _ (Twist.support_unary ..))

theorem nick_page (u : Page d r U) (i : A) (x : Tick) : Page d r (nick U i x) := by
  obtain ⟨l,s⟩ := good_iff.mp u
  refine good_iff.mpr ⟨(l.union (Set.finite_singleton _)).subset (nick_live ..),?_⟩
  simpa [nick] using s

theorem nick_le (U : Twist A Pole Seam) (i : A) (x : Tick) : nick U i x ≤ U :=
  sub_le_self _ (Twist.unary_nonneg _ x.nonneg)

variable (z : D)
abbrev seen (u : Page d r U) := (F.eval z).obj (W.old.raw u)
abbrev run (u : Page d r U) (v : Page d r V) (a : U ≤ V) :=
  (F.eval z).map (W.old.rawMap u v a)

def check (u : Page d r U) (i : A) (x : Tick) : Subobject (W.seen z u) :=
  imageSubobject (W.run z (nick_page u i x) u (nick_le ..))

/-- Seam kernel, with tests on the global axes. -/
def focus (u : Page d r U) (s : SeamTuple A Seam) : Subobject (W.seen z u) :=
  ⨅ (i : A) (j : A) (_ : i ≠ j) (x : Tick) (y : Tick) (_ : (s i j).Qual x y),
    W.check z u i x ⊔ W.check z u j y

variable {W z} {u : Page d r U} {s : SeamTuple A Seam}

theorem le_focus {X : Subobject (W.seen z u)} :
    X ≤ W.focus z u s ↔ ∀ i j, i ≠ j → ∀ x y, (s i j).Qual x y →
      X ≤ W.check z u i x ⊔ W.check z u j y := by
  simp only [focus,le_iInf_iff]

theorem qual_ne {s : Seam} {x y} (q : s.Qual x y) : s ≠ 0 := by
  rintro rfl
  exact Profile.not_qual_zero q

theorem focus_zero : W.focus z u 0 = ⊤ :=
  top_unique (le_focus.mpr fun _ _ _ _ _ q => (qual_ne q rfl).elim)

variable (W z)

theorem check_via {i x} (v : Page d r V) (h : V ≤ U) (e : V = nick U i x) :
    W.check z u i x = imageSubobject (W.run z v u h) := by subst V; rfl

section

variable (k : I ↪ A)

abbrev seqs := testWin d W.old (F.eval z) k

theorem check_key (t : d.Row I) (B) (i x) :
    W.check z (d.keyGood r k t B) (k i) x = cut ((W.seqs z k).obj t) B i x.nonneg := by
  apply W.check_via z (d.keyGood r k t (lower B i x.pole))
    (winKey_mono k le_rfl (lower_le _ _ x.nonneg))
  rw [nick,← Twist.extend_unary k,winKey,winKey,← Twist.inflate_sub]
  congr 1
  refine Twist.ext (funext fun j => ?_) (by simp)
  by_cases h : j = i <;> simp [h]

theorem focus_key (t : d.Row I) (B) (s : SeamTuple I Seam) :
    W.focus z (d.keyGood r k t B) (s.extend k) = seamKernel ((W.seqs z k).obj t) B s := by
  apply le_antisymm
  · apply (le_seamKernel (V := ((W.seqs z k).obj t)) (B := B)).mpr
    refine fun i j ij => le_pairKernel.mpr fun x y q => ?_
    have h := le_focus.mp (le_refl (W.focus z (d.keyGood r k t B) (s.extend k)))
      (k i) (k j) (k.injective.ne ij) x y (by simpa using q)
    rw [check_key _ _ _ t,check_key _ _ _ t] at h
    exact h
  · refine le_focus.mpr fun i j ij x y q => ?_
    have n := qual_ne q
    obtain ⟨i,rfl⟩ : i ∈ Set.range k :=
      not_not.mp fun h => n (SeamTuple.extend_eq_zero_left _ _ h _)
    obtain ⟨j,rfl⟩ : j ∈ Set.range k :=
      not_not.mp fun h => n (SeamTuple.extend_eq_zero_right _ _ _ h)
    erw [W.check_key z k t B i x,W.check_key z k t B j y]
    rw [SeamTuple.extend_apply] at q
    exact (seamKernel_le i j).trans (pairKernel_le_test q)

theorem focus_diff (t : d.Row I) (B) (s : SeamTuple I Seam) :
    W.focus z (d.keyGood r k t B) ((winKey r k t.val B).seam - (winKey r k s B).seam) =
      seamKernel ((W.seqs z k).obj t) B (t.val - s) := by
  rw [← focus_key]
  simp [winKey]

end

/-- Valid projector at U for new sections at B. -/
structure Valid (_ : Page e r B) (u : Page d r U) (_ : B ≤ U) (p : W.old.raw u ⟶ W.old.raw u) : Prop where
  pole : B.pole = U.pole
  idem : p ≫ p = p
  image (z : D) : imageSubobject ((F.eval z).map p) = W.focus z u (U.seam - B.seam)

theorem valid_id (u : Page d r U) : W.Valid (W.g.le.good u) u le_rfl (𝟙 _) where
  pole := rfl
  idem := Category.id_comp _
  image z := by simp [focus_zero,← push_top]

theorem fix_image {C : Type*} [Category* C] [Abelian C] {X Y : C}
    {f : X ⟶ Y} {p} (e : f ≫ p = f) :
    (imageSubobject f).arrow ≫ p = (imageSubobject f).arrow := by
  rw [← cancel_epi (factorThruImageSubobject f),← Category.assoc]
  simpa using e

theorem fix_less {C : Type*} [Category* C] [Abelian C] {Y : C}
    {U V : Subobject Y} {p} (e : V.arrow ≫ p = V.arrow) (h : U ≤ V) :
    U.arrow ≫ p = U.arrow := by
  rw [← ofLE_arrow h,Category.assoc,e]

include W in theorem range_of_image {X Y Z : Raw R}
    (f : X ⟶ Z) (g : Y ⟶ Z)
    (l : Z ⟶ Y) (e : g ≫ l ≫ g = g)
    (h : ∀ z, imageSubobject ((F.eval z).map f) ≤ imageSubobject ((F.eval z).map g)) :
    RangeLE f g := by
  refine ⟨f ≫ l, sub_eq_zero.mp (W.sound.measures.detects fun z => ?_)⟩
  rw [Functor.map_sub,Category.assoc,Functor.map_comp,sub_eq_zero]
  exact fixing rfl (fix_less (fix_image (by rw [← Functor.map_comp,e])) (h z))

/-- Image in a common old upper. -/
abbrev placed (B : Twist A Pole Seam) (u : Page d r U) (v : Page d r V) (a : U ≤ V) :=
  push (W.run z u v a) (W.focus z u (U.seam - B.seam))

section

variable (k : I ↪ A)

theorem placed_key (s : e.Row I) (t v : d.Row I)
    (f : s.val ≤ t.val) (g : t ≤ v) {B C} (h : B ≤ C) :
    W.placed z (winKey r k s.val B)
      (d.keyGood r k t B) (d.keyGood r k v C) (winKey_mono k g h) =
    push (((W.seqs z k).obj v).go h)
      (seamKernel ((W.seqs z k).obj v) B (v.val - s.val)) := by
  let b := W.lit.bright z
  have q := (b.shift k g).push_further (b.superb k t) f
    (t.property.null.sub s.property.null) B
  unfold placed run
  rw [← W.old.rawMap_comp (d.keyGood r k t B) (d.keyGood r k v B)
    (d.keyGood r k v C) (winKey_mono k g le_rfl) (winKey_mono k le_rfl h),
    Functor.map_comp,push_comp,W.focus_diff,← q]
  rfl

/-- Put a finite live set in a window. -/
theorem in_key {I : Type} [Finite I] {d : Stage} {U : Twist A Pole Seam} (k : I ↪ A)
    (u : Page d r U) (s : U.live r ⊆ Set.range k) :
    ∃ (t : d.Row I) (B : I → Pole), U = winKey r k t.val B :=
  ⟨⟨U.seam.restrict k,(good_iff.mp u).2.restrict k⟩, U.pole ∘ k,
    (Twist.inflate_restrict r k s).symm⟩

theorem two_key (b : Page e r B) (u : Page d r U)
    (p : B.pole = U.pole) (i : B ≤ U)
    (c : B.live r ∪ U.live r ⊆ Set.range k) :
    ∃ (s : e.Row I) (t : d.Row I) (C : I → Pole), s.val ≤ t.val ∧
      B = winKey r k s.val C ∧ U = winKey r k t.val C := by
  obtain ⟨s,H,rfl⟩ := in_key k b (Set.union_subset_iff.mp c).1
  obtain ⟨t,J,rfl⟩ := in_key k u (Set.union_subset_iff.mp c).2
  have : H = J := funext fun i => by simpa [winKey] using congrFun p (k i)
  subst J
  exact ⟨s,t,H,((Twist.inflate_le_inflate_iff ..).mp i).2,rfl,rfl⟩

end

theorem live_cover {s : Set A} (h : s.Finite) :
    ∃ (n : ℕ) (k : Fin n ↪ A), s ⊆ Set.range k := by
  let := h.fintype
  obtain ⟨n,⟨f⟩⟩ := Finite.exists_equiv_fin s
  exact ⟨n, f.symm.toEmbedding.trans ⟨_,Subtype.val_injective⟩,
    fun x hx => ⟨f ⟨x,hx⟩,congrArg Subtype.val (f.symm_apply_apply _)⟩⟩

variable {v : Page d r V} {w : Page d r Z}

theorem placed_mono (b : Page e r B) (t : Page e r T)
    (p : B.pole = U.pole) (q : T.pole = V.pole)
    (i : B ≤ U) (j : T ≤ V) (h : B ≤ T) (a : U ≤ Z) (c : V ≤ Z) :
    W.placed z B u w a ≤ W.placed z T v w c := by
  obtain ⟨n,k,cover⟩ := live_cover
    ((((good_iff.mp b).1.union (good_iff.mp u).1).union
      ((good_iff.mp t).1.union (good_iff.mp v).1)).union (good_iff.mp w).1)
  obtain ⟨cw,cz⟩ := Set.union_subset_iff.mp cover
  obtain ⟨ca,cc⟩ := Set.union_subset_iff.mp cw
  obtain ⟨s,x,H,sx,rfl,rfl⟩ := two_key k b u p i ca
  obtain ⟨l,y,J,ly,rfl,rfl⟩ := two_key k t v q j cc
  obtain ⟨m,K,rfl⟩ := in_key k w cz
  have am := (Twist.inflate_le_inflate_iff ..).mp a
  have cm := (Twist.inflate_le_inflate_iff ..).mp c
  have hj : H ≤ J := ((Twist.inflate_le_inflate_iff ..).mp h).1
  have sl : s.val ≤ l.val := ((Twist.inflate_le_inflate_iff ..).mp h).2
  rw [W.placed_key z k s x m sx am.2 am.1,W.placed_key z k l y m ly cm.2 cm.1]
  rw [← ((W.seqs z k).obj m).go_go hj cm.1,push_comp]
  exact push_mono _ ((seamKernel_go ..).trans
    (seamKernel_anti (sub_le_sub_left sl _)))

variable {W} {b : Page e r B} {t : Page e r T} {i : B ≤ U} {j : T ≤ V}

theorem Valid.nest {p q} (P : W.Valid b u i p) (Q : W.Valid t v j q)
    (h : B ≤ T) (w : Page d r Z) (a : U ≤ Z) (c : V ≤ Z) :
    RangeLE (p ≫ W.old.rawMap u w a) (q ≫ W.old.rawMap v w c) := by
  apply W.range_of_image _ _ (retraction (W.old.rawMap v w c))
  · rw [Category.assoc,IsSplitMono.id_assoc,← Category.assoc,Q.idem]
  · intro z
    rw [Functor.map_comp,Functor.map_comp,image_comp,image_comp,P.image,Q.image]
    exact W.placed_mono z b t P.pole Q.pole i j h a c

end Bench

/-!
Family production of valid projectors. Scalar descent plan.
-/

variable {Ω : ι → Set A} {T U : ι → Twist A Pole Seam}

theorem Stage.Grow.roof (g : d.Grow e) (t : (e.page A r).Fits b Ω T) :
    ∃ U, (d.page A r).Fits b Ω U ∧ T ≤ U ∧ ∀ j, (T j).pole = (U j).pole := by
  have f : (LocalLayout A Seam r).Fits b Ω T := ⟨(fam_iff.mp t.fam).1,t.span⟩
  cases g
  · exact ⟨_,fits_rect f,fun j => ⟨le_rfl,(t.good j).2.2⟩,fun _ => rfl⟩
  · exact ⟨_,Seam.ceiling.fits_pos f,fun _ => Seam.ceiling.le_ceiling _,fun _ => rfl⟩

namespace Bench
variable (W)

/-- Can form a VP projector with the required sensor images. -/
def Promise (t : (e.page A r).Fits b Ω T) (u : (d.page A r).Fits b Ω U) (i : T ≤ U) : Prop :=
  ∃ p : W.old.obj u ⟶ W.old.obj u, ∀ j, W.Valid (t.good j) (u.good j) (i j) (p.raw j)

section

variable (k : ι → I ↪ A)

theorem promise_key (s : e.RowV I b) (t : d.RowV I b) (h : s.val ≤ t.val) (B) :
    W.Promise (e.keyFits r k s B) (d.keyFits r k t B)
      (fun j => winKey_mono _ (fun l i => h l i j) le_rfl) := by
  obtain ⟨p,hp,e⟩ := W.projector k s t h B
  refine ⟨p,fun j => ⟨?_,congrArg (fun g => g.raw j) hp,fun z => ?_⟩⟩
  · funext a
    by_cases q : a ∈ Set.range (k j)
    · obtain ⟨_,rfl⟩ := q
      simp [winKey]
    · simp [winKey,q]
  · exact (e j z).trans (W.focus_diff z (k j) (rowAt j t) (atPole j B) (atSeam j s.val)).symm

def restrictRow (t : (d.page A r).Fits b Ω T) (ht : LocalFam r b.u T) : d.RowV I b :=
  ⟨(ht.cut k).seam, ok_iff.mpr fun _ _ => (allows_ctrl _).mpr fun z =>
    ok_iff.mp (good_iff.mp (t.good z)).2 ..⟩

variable (t : (e.page A r).Fits b Ω T) (u : (d.page A r).Fits b Ω U) (i : T ≤ U)
    (p : ∀ j, (T j).pole = (U j).pole)
    (ht : LocalFam r b.u T) (hu : LocalFam r b.u U)
    (c : ∀ j, Set.range (k j) = (T j).live r ∪ (U j).live r)

include t u i p ht hu c

omit t u i p ht hu c in
theorem pass_key {I ι : Type} [Finite I] {b : Budget ι} {d e : Stage}
    {Ω : ι → Set A} {T U : ι → Twist A Pole Seam} (k : ι → I ↪ A)
    (t : (e.page A r).Fits b Ω T) (u : (d.page A r).Fits b Ω U) (i : T ≤ U)
    (p : ∀ j, (T j).pole = (U j).pole)
    (ht : LocalFam r b.u T) (hu : LocalFam r b.u U)
    (c : ∀ j, Set.range (k j) = (T j).live r ∪ (U j).live r) :
    ∃ (s : e.RowV I b) (v : d.RowV I b) (B : I → Pv b), s.val ≤ v.val ∧
      T = keyV r k s B ∧ U = keyV r k v B := by
  refine ⟨restrictRow k t ht,restrictRow k u hu,(ht.cut k).pole,
    fun _ _ j => (i j).2 _ _,?_,?_⟩
  · exact (funext (ht.inflate_cut k (fun j => Set.subset_union_left.trans (c j).ge))).symm
  · have : (ht.cut k).pole = (hu.cut k).pole :=
      funext fun a => Ctrl.ext (funext fun j => congrFun (p j) (k j a))
    rw [this]
    exact (funext (hu.inflate_cut k (fun j => Set.subset_union_right.trans (c j).ge))).symm

theorem promise_cover : W.Promise t u i := by
  have g (j) : M (Set.range (k j)) ≤ M (Ω j) :=
    M.mono ((c j).le.trans (Set.union_subset (t.span j) (u.span j)))
  obtain ⟨s,v,B,h,rfl,rfl⟩ := pass_key k t u i p ht hu c
  obtain ⟨f,hf⟩ := W.promise_key k s v h B
  exact ⟨(VP.enlarge g).map f,hf⟩

end

section
open Filter
variable (t : (e.page A r).Fits b Ω T) (u : (d.page A r).Fits b Ω U) (i : T ≤ U)
    (p : ∀ j, (T j).pole = (U j).pole)
include p

theorem promise_hard (ht : LocalFam r b.u T) (hu : LocalFam r b.u U) :
    W.Promise t u i := by
  unfold Promise
  apply VP.exists_hom_window _ (BoundedCard.union ht.bound hu.bound)
  intro J g n k c
  exact W.promise_cover k (t.reindex g (.refl _)) (u.reindex g (.refl _))
    (fun j => i (g j)) (fun j => p (g j))
    (ht.reindex g (.refl _)) (hu.reindex g (.refl _)) c

theorem promise : W.Promise t u i := by
  unfold Promise
  apply VP.exists_hom_relax
  exact (Eventually.and (fam_iff.mp t.fam).1 (fam_iff.mp u.fam).1).mono fun _ h a =>
    W.promise_hard (t.reindex id a) (u.reindex id a) i p h.1 h.2

end

def plan : W.old.Plan W.g.le where
  Valid := W.Valid
  idem h := h.idem
  id := W.valid_id
  nest h k g _ z := h.nest k g z
  exists_valid t := by
    obtain ⟨_,u,i,p⟩ := W.g.roof t
    exact ⟨_,u,i,W.promise t u i p⟩

section
variable {B V : Twist A Pole Seam}

theorem valid_any (t : Page e r B) (u : Page d r V) (i : B ≤ V) (p : B.pole = V.pole) :
    ∃ q, W.Valid t u i q := by
  let b : Budget Unit := ⟨0,0⟩
  obtain ⟨f,hf⟩ := W.promise (b := b)
    ⟨(e.page A r).const b t, fun _ => Set.subset_univ _⟩
    ⟨(d.page A r).const b u, fun _ => Set.subset_univ _⟩
    (fun _ => i) (fun _ => p)
  exact ⟨_,hf ()⟩

theorem image_range {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : RangeLE f g) :
    imageSubobject f ≤ imageSubobject g := by
  obtain ⟨_,rfl⟩ := h
  exact imageSubobject_comp_le ..

variable {W} {Y : Scalar (e.page A r) L M} {link : (Y.restrict W.g.le).Eqv W.X}
    (l : W.plan.Realizes (V := Y.toScalarCore) link.toEqv)
include l

theorem image_realizes (t : Page e r B) (u : Page d r V) (i : B ≤ V)
    (p : B.pole = V.pole) (z : D) :
    imageSubobject ((F.eval z).map
      (ScalarCore.Eqv.rawInc (V := Y.toScalarCore) link.toEqv t u i)) =
        W.focus z u (V.seam - B.seam) := by
  obtain ⟨_,hq⟩ := W.valid_any t u i p
  have h := (l hq).map (F.eval z)
  exact (le_antisymm (image_range h.1) (image_range h.2)).trans (hq.image z)

theorem landing_realizes : Nonempty (Landing W) := by
  refine ⟨Y,link,?_⟩
  intro I _ k s t h B z
  refine (image_realizes l _ _ _ ?_ z).trans (W.focus_diff z k t B s.val)
  funext a
  by_cases q : a ∈ Set.range k
  · obtain ⟨_,rfl⟩ := q
    simp [winKey]
  · simp [winKey,q]

end
end Bench
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
