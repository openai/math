import OAI.Geometry.Skein.Collar.ExpressionFamilies
import OAI.Geometry.Skein.Collar.SmoothFamilies

/-!
Linear interpolation joins aligned embeddings of collars and preserves their separation and labels.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

/-- Scalar interpolation. -/
def lerpScalar (s : unitInterval) (x y : ℝ) : ℝ :=
  (1 - s.1) * x + s.1 * y

lemma lerpScalar_refl (s : unitInterval) (x) : lerpScalar s x x = x := by
  unfold lerpScalar
  ring

lemma lerpScalar_lt (s : unitInterval) {x x' y y' : ℝ} (hx : x < x') (hy : y < y') :
    lerpScalar s x y < lerpScalar s x' y' := by
  unfold lerpScalar
  rcases s.2.1.eq_or_lt with h | h
  · simpa [← h] using hx
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr s.2.2))
      (mul_lt_mul_of_pos_left hy h)

def lerpBand (s : unitInterval) (x y : Band) : Band :=
  ⟨lerpScalar s x y,
    (lerpScalar_refl s _).symm.trans_lt (lerpScalar_lt s x.2.1 y.2.1),
    (lerpScalar_lt s x.2.2 y.2.2).trans_eq (lerpScalar_refl s _)⟩

lemma lerpBand_refl (s : unitInterval) (x : Band) : lerpBand s x x = x :=
  Subtype.ext (lerpScalar_refl s _)

lemma lerpBand_lt (s : unitInterval) {x x' y y' : Band} (hx : x < x') (hy : y < y') :
    lerpBand s x y < lerpBand s x' y' := lerpScalar_lt s hx hy

lemma localDiffeo_val_band (x : Band) : LocalDiffeoAt openBand R Subtype.val x :=
  localDiffeoAt_val (A := R) ⟨Band, (show IsOpen (Ioo (-1 : ℝ) 1) from isOpen_Ioo)⟩ x

lemma smoothOn_band {A : OpenManifold n} {f : A.X → Band} {s : Set A.X} {x : A.X}
    (h : SmoothGermWithin A R (Subtype.val ∘ f) s x) (hx : x ∈ s) :
    SmoothGermWithin A openBand f s x := by
  have a := localDiffeo_val_band (f x)
  exact (a.localDiffeoAt_inv.smoothAt.compOn h hx).congr
    (((h.continuous hx).eventually a.right).mono fun _ => Subtype.ext)

lemma smoothOn_lerpBand {A : OpenManifold n} {f g : A.X → Band} {r : A.X → unitInterval}
    {s : Set A.X} {x : A.X}
    (hr : SmoothGermWithin A R (fun y => (r y).val) s x)
    (hf : SmoothGermWithin A openBand f s x)
    (hg : SmoothGermWithin A openBand g s x) (hx : x ∈ s) :
    SmoothGermWithin A openBand (fun y => lerpBand (r y) (f y) (g y)) s x :=
  smoothOn_band
    ((((smoothAt_const _).smoothGermWithin.sub hr).mul ((localDiffeo_val_band _).smoothAt.compOn hf
            hx)).add
      (hr.mul ((localDiffeo_val_band _).smoothAt.compOn hg hx)))
    hx

private lemma localDiffeo_band {f : Band → Band} {x}
    (h : LocalDiffeoAt openBand R (Subtype.val ∘ f) x) :
    LocalDiffeoAt openBand openBand f x := by
  have a := localDiffeo_val_band (f x)
  exact (a.localDiffeoAt_inv.comp h).congr
    ((h.continuous.eventually a.right).mono fun _ => Subtype.ext)

namespace BandEmbedding

private def nearby (a : BandEmbedding) (x : Band) : ℝ → ℝ :=
  fun t => (a.mapBand ((localDiffeo_val_band x).inv t)).1

private lemma localDiffeo_nearby (a : BandEmbedding) (x : Band) :
    LocalDiffeoAt R R (a.nearby x) x.1 :=
  ((localDiffeo_val_band _).comp (a.localDiffeo _)).comp (localDiffeo_val_band x).localDiffeoAt_inv

private lemma has_nearby (a : BandEmbedding) (x : Band) :
    HasDerivAt (a.nearby x) (deriv (a.nearby x) x.1) x.1 :=
  (((smoothAt_self_iff _ _ _ _).mp (localDiffeo_nearby a x).smoothAt).self_of_nhds.differentiableAt
    (by simp)).hasDerivAt

private lemma sign (a : BandEmbedding) (x : Band) :
    if a.rev then deriv (a.nearby x) x.1 < 0 else 0 < deriv (a.nearby x) x.1 := by
  have i : Injective (fderiv ℝ (a.nearby x) x.1) := by
    have := (localDiffeo_nearby a x).bij.1
    rwa [d_self] at this
  have nz : deriv (a.nearby x) x.1 ≠ 0 := by
    rw [← fderiv_apply_one_eq_deriv]
    exact fun h => one_ne_zero (i (h.trans (map_zero _).symm))
  let s : Set ℝ := {t | ((localDiffeo_val_band x).inv t).1 = t}
  have hs : s ∈ 𝓝 x.1 := (localDiffeo_val_band x).right
  let k : ℝ → Band := (localDiffeo_val_band x).inv
  have m : MonotoneOn k s :=
    fun _ h _ ha l => show (k _).1 ≤ (k _).1 from (Eq.trans_le h (l.trans (le_of_eq (Eq.symm ha))))

  have d := a.strict
  split_ifs at d ⊢
  · have : AntitoneOn (a.nearby x) s := fun _ h _ k l => d.antitone (m h k l)
    refine lt_of_le_of_ne ?_ nz
    rw [← derivWithin_of_mem_nhds hs]
    exact this.derivWithin_nonpos
  · have : MonotoneOn (a.nearby x) s := fun _ h _ k l => d.monotone (m h k l)
    refine lt_of_le_of_ne ?_ nz.symm
    rw [← derivWithin_of_mem_nhds hs]
    exact this.derivWithin_nonneg

private lemma localDiffeo_lerpScalar (s : unitInterval) (a b : BandEmbedding) (e : a.rev = b.rev)
    (x : Band) :
    LocalDiffeoAt openBand R (fun y => lerpScalar s (a.mapBand y) (b.mapBand y)) x := by
  let f : ℝ → ℝ := fun t => lerpScalar s (a.nearby x t) (b.nearby x t)
  have h : SmoothAt R R f x.1 :=
    ((smoothAt_const _).mul (localDiffeo_nearby a x).smoothAt).add
      ((smoothAt_const _).mul (localDiffeo_nearby b x).smoothAt)
  have hf : deriv f x.1 ≠ 0 := by
    rw [show deriv f x.1 = lerpScalar s (deriv (a.nearby x) x.1) (deriv (b.nearby x) x.1)
          from (((has_nearby a x).const_mul _).add ((has_nearby b x).const_mul _)).deriv]
    have ga := sign a x
    rw [e] at ga
    have gb := sign b x
    rw [← lerpScalar_refl s 0]
    split_ifs at ga gb
    · exact (lerpScalar_lt s ga gb).ne
    · exact (lerpScalar_lt s ga gb).ne'
  have d : Surjective (derivAt R R f x.1) := by
    rw [d_self]
    exact LinearMap.surjective_of_ne_zero (f := (fderiv ℝ f x.1).toLinearMap)
      (fun hz => hf (fderiv_apply_one_eq_deriv.symm.trans (DFunLike.congr_fun hz 1)))
  have hh := h.localDiffeoAt_surjective d rfl
  have hh' : LocalDiffeoAt openBand R (f ∘ Subtype.val) x := hh.comp (localDiffeo_val_band x)
  exact hh'.congr
    ((localDiffeo_val_band x).left.mono fun _ eq =>
      congrArg (fun y => lerpScalar s (a.mapBand y) (b.mapBand y)) eq)

def interpolate (s : unitInterval) (a b : BandEmbedding) (e : a.rev = b.rev) : BandEmbedding where
  mapBand y := lerpBand s (a.mapBand y) (b.mapBand y)
  localDiffeo x := localDiffeo_band (localDiffeo_lerpScalar s a b e x)
  rev := a.rev
  strict := by
    have ha := a.strict
    have hb := b.strict
    rw [← e] at hb
    split_ifs at ha hb ⊢ <;> intro _ _ l <;> exact lerpBand_lt s (ha l) (hb l)

end BandEmbedding

lemma lerpBand_zero (x y : Band) : lerpBand 0 x y = x := by
  ext; simp [lerpBand, lerpScalar]

lemma lerpBand_one (x y : Band) : lerpBand 1 x y = y := by
  ext; simp [lerpBand, lerpScalar]

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

variable {U V W : CollaredRegion}

namespace Interpolation
variable {a b : Embedding U W}

private def step (a b : Embedding U W) (r : unitInterval) (x t) :=
  lerpBand r ((a.profile x).mapBand t) ((b.profile x).mapBand t)

private def pair (a b : Embedding U W) (r : unitInterval) (p : U.surface.X × Band) :=
  (a.base p.1, step a b r p.1 p.2)

private def expression (a b : Embedding U W) (r : unitInterval) (z : U.chamber.inside.X) :
    W.chamber.inside.X := by
  classical
  exact if h : z ∈ range U.slot then W.slot (pair a b r h.choose) else a.ambient.f z

private lemma expression_slot (r : unitInterval) (p) :
    expression a b r (U.slot p) = W.slot (pair a b r p) := by
  unfold expression
  rw [dite_eq_left (mem_range_self p), U.inj (mem_range_self (f := U.slot) p).choose_spec]

private lemma expression_core (r : unitInterval) {z} (hz : z ∈ U.core) :
    expression a b r z = a.ambient.f z := dite_eq_right hz

private lemma expression_zero : expression a b 0 = a.ambient.f := by
  funext z
  by_cases hz : z ∈ range U.slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := hz
    rw [expression_slot, a.slot]
    simp only [pair, step, lerpBand_zero]
  · exact expression_core _ hz

private lemma tail (e : a.Equivalent b) :
    ∀ᶠ d : Half in atTop, ∀ s x, U.anchor x s → ∀ t, d.1 < toward s t →
      (a.profile x).mapBand t = (b.profile x).mapBand t := by
  refine eventually_all.mpr fun s => ?_
  have hs : (range fun x : {x // U.anchor x s} => (a.profile x, b.profile x)).Finite :=
    (a.fin.prod b.fin).subset (by
      rintro _ ⟨x, rfl⟩; exact ⟨mem_range_self _, mem_range_self _⟩)
  exact (ev_finite hs (fun x => eventually_endFilter_cut (e.germ _ _ x.2))
      (by
        intro d x y eq h
        obtain ⟨a1, a2⟩ := Prod.mk.inj eq
        rwa [← a1, ← a2])).mono fun _ h x hx => h ⟨x, hx⟩

private lemma near (e : a.Equivalent b) {z} (hz : z ∈ U.core) :
    ∀ᶠ y in 𝓝 z, ∀ r, expression a b r y = a.ambient.f y := by
  obtain ⟨d, hd⟩ := (tail e).exists
  refine mem_of_superset (CollaredRegion.near_core hz d) fun y hy r => ?_
  by_cases h : y ∈ range U.slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := h
    obtain ⟨s, hx, l⟩ := outside_mid hy
    rw [expression_slot, a.slot]
    simp only [pair, step, hd _ _ hx _ l, lerpBand_refl]
  · exact expression_core r h

private lemma pair_localDiffeo (e : a.Equivalent b) (r : unitInterval) (p) :
    LocalDiffeoAt (U.surface.prod openBand) (W.surface.prod openBand) (pair a b r) p := by
  obtain ⟨x, t⟩ := p
  refine ((a.localDiffeo x).prod ((BandEmbedding.interpolate r _ _ (e.rev x)).localDiffeo t)).congr
    ?_
  filter_upwards [continuous_fst.continuousAt.eventually ((a.frozen x).and (b.frozen x))]
    with p hp
  unfold pair step
  rw [hp.1, hp.2]
  rfl

private lemma expression_localDiffeo (e : a.Equivalent b) (r : unitInterval) (z) :
    LocalDiffeoAt (Inner U.chamber) (Inner W.chamber) (expression a b r) z := by
  by_cases hz : z ∈ range U.slot
  · obtain ⟨p, rfl⟩ := hz
    refine ((W.localDiffeo _).comp ((pair_localDiffeo e r _).comp
          (U.localDiffeo p).localDiffeoAt_inv)).congr ?_
    exact (U.localDiffeo p).right.mono fun _ h =>
      (expression_slot _ _).symm.trans (congrArg _ h)
  · exact (a.e_localDiffeo z).congr ((near e hz).mono fun _ h => (h r).symm)

private def transit (x : ℝ) : unitInterval :=
  ⟨Real.smoothTransition x, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma silky {P : OpenManifold n} {x : P.X} {f : P.X → ℝ} {g h : P.X → Band}
    (hf : SmoothAt P R f x) (hg : SmoothAt P openBand g x) (hh : SmoothAt P openBand h x) :
    SmoothAt P openBand (fun y => lerpBand (transit (f y)) (g y) (h y)) x := by
  have t : SmoothAt R R Real.smoothTransition (f x) :=
    (smoothAt_self_iff _ _ _ _).mpr
      (.of_forall fun _ => Real.smoothTransition.contDiff.contDiffAt)
  exact (smoothOn_lerpBand (r := fun y => transit (f y)) (t.comp hf).smoothGermWithin
    hg.smoothGermWithin hh.smoothGermWithin (mem_univ x)).smoothAt univ_mem

private lemma pair_smooth (x : ℝ × (U.surface.X × Band)) :
    SmoothAt (R.prod (U.surface.prod openBand)) (W.surface.prod openBand)
      (fun y => pair a b (transit y.1) y.2) x := by
  exact SmoothAt.pair (((a.pair_localDiffeo _).smoothAt.comp smoothAt_snd).fst)
    (silky smoothAt_fst ((a.pair_localDiffeo _).smoothAt.comp smoothAt_snd).snd
      ((b.pair_localDiffeo _).smoothAt.comp smoothAt_snd).snd)

private lemma expression_smooth (e : a.Equivalent b) (t : ℝ) (z) :
    SmoothAt (R.prod (Inner U.chamber)) (Inner W.chamber)
      (fun y => expression a b (transit y.1) y.2) (t, z) := by
  by_cases hz : z ∈ range U.slot
  · obtain ⟨p, rfl⟩ := hz
    refine ((W.localDiffeo _).smoothAt.comp ((pair_smooth (a := a) (b := b) _).comp
      (smoothAt_fst.pair ((U.localDiffeo p).localDiffeoAt_inv.smoothAt.comp smoothAt_snd)))).congr ?_
    exact ((continuous_snd.continuousAt (x := (t, U.slot p))).eventually
        (U.localDiffeo p).right).mono fun _ h =>
      (expression_slot _ _).symm.trans (congrArg _ h)
  · exact ((a.e_localDiffeo z).smoothAt.comp smoothAt_snd).congr
      (((continuous_snd.continuousAt (x := (t, z))).eventually (near e hz)).mono fun _ h => (h _).symm)

private lemma positive (e : a.Equivalent b) (r : unitInterval) :
    Manifold.Orientation.PreservesOrientation U.chamber.inside.orientation
      W.chamber.inside.orientation (expression a b r) := by
  have h0 : transit 0 = 0 := Subtype.ext Real.smoothTransition.zero
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc zero_le_one
    Real.smoothTransition.continuous.continuousOn
    (show r.1 ∈ _ from ⟨Real.smoothTransition.zero.trans_le r.2.1,
      r.2.2.trans_eq Real.smoothTransition.one.symm⟩)
  rw [← show transit s = r from Subtype.ext hs]
  exact Manifold.Orientation.PreservesOrientation.along (P := R) (fun t : ℝ => expression a b
      (transit t))
    (show IsPreconnected (univ : Set ℝ) from isPreconnected_univ)
    (fun _ _ _ => Filter.Eventually.self_of_nhds (expression_smooth e _ _))
    (fun _ _ => expression_localDiffeo e _)
    (mem_univ (0 : ℝ)) (mem_univ s)
    (by rw [h0, expression_zero]; exact a.ambient.preservesOrientation)

variable {c d : Embedding V W}

private lemma bounce {r : unitInterval}
    (h : ∀ x y, a.base x = c.base y → ∀ t u, step a b r x t = step c d r y u →
      (a.profile x).mapBand t = (c.profile y).mapBand u)
    {z w} (e : expression a b r z = expression c d r w) :
    a.ambient.f z = c.ambient.f w := by
  by_cases hz : z ∈ range U.slot <;> by_cases hw : w ∈ range V.slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := hz
    obtain ⟨⟨y, u⟩, rfl⟩ := hw
    rw [expression_slot, expression_slot] at e
    obtain ⟨e, l⟩ := Prod.mk.inj (W.inj e)
    rw [a.slot, c.slot]
    exact congrArg _ (Prod.ext e (h _ _ e _ _ l))
  · obtain ⟨_, rfl⟩ := hz
    rw [expression_slot, expression_core r hw] at e
    exact (c.core hw ⟨_, e⟩).elim
  · obtain ⟨_, rfl⟩ := hw
    rw [expression_core r hz, expression_slot] at e
    exact (a.core hz ⟨_, e.symm⟩).elim
  · rwa [expression_core r hz, expression_core r hw] at e

private lemma sep (r : unitInterval)
    (p : Align a b c d)
    {x y} (e : a.base x = c.base y)
    (h : ∀ t u, (a.profile x).mapBand t ≠ (c.profile y).mapBand u)
    (k : ∀ t u, (b.profile x).mapBand t ≠ (d.profile y).mapBand u)
    (t u) :
    step a b r x t ≠ step c d r y u := by
  have l := (BandEmbedding.earlier_iff h t u).trans
    ((p x y e).trans (BandEmbedding.earlier_iff k t u).symm)
  rcases (h t u).lt_or_gt with hl | hl
  · exact (lerpBand_lt r hl (l.mp hl)).ne
  · exact (lerpBand_lt r hl (lt_of_le_of_ne
      (not_lt.mp (mt l.mpr (not_lt.mpr hl.le))) (k t u).symm)).ne'

private lemma inject (e : a.Equivalent b) (p : Align a b a b) (r : unitInterval) :
    Injective (expression a b r) := by
  intro _ _ h
  refine a.ambient.inj (bounce ?_ h)
  intro x y l t u he
  by_cases hx : x = y
  · subst y
    rw [(BandEmbedding.interpolate r _ _ (e.rev x)).inj he]
  · exact (sep r p l
      (fun _ _ g => hx (a.leaf_unique l g))
      (fun _ _ g => hx (b.leaf_unique (by rwa [← e.f]) g))
      t u he).elim

lemma finite_of_kernel {X A B C : Type} {f : X → A} {g : X → B} {z : X → C}
    (hf : (range f).Finite) (hg : (range g).Finite)
    (h : ∀ x y, f x = f y → g x = g y → z x = z y) :
    (range z).Finite := by
  let p x := (f x, g x)
  have : Finite (range p) := (hf.prod hg).subset (by
    rintro _ ⟨x, rfl⟩
    exact ⟨mem_range_self _, mem_range_self _⟩)
  choose s hs using fun y : range p => y.prop
  refine (finite_range (z ∘ s)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨p x, mem_range_self _⟩, h _ _ (congrArg Prod.fst (hs _)) (congrArg Prod.snd (hs _))⟩

private lemma germ_step (e : a.Equivalent b) (r : unitInterval) (x s)
    (hx : U.anchor x s) :
    (a.profile x).mapBand =ᶠ[endFilter s] step a b r x := by
  filter_upwards [e.germ _ _ hx] with t ht
  unfold step
  rw [ht, lerpBand_refl]

def interpolate (e : a.Equivalent b) (p : Align a b a b) (r : unitInterval) : Embedding U W where
  ambient := ⟨expression a b r, positive e r, inject e p r⟩
  core := fun _ hz => by
    change expression _ _ _ _ ∈ _
    rw [expression_core _ hz]
    exact a.core hz
  base := a.base
  localDiffeo := a.localDiffeo
  profile x := BandEmbedding.interpolate r _ _ (e.rev x)
  fin := finite_of_kernel a.fin b.fin (fun x y hx hy =>
    BandEmbedding.ext (funext fun t => by
      change step a b r x t = step a b r y t
      unfold step; rw [hx, hy]))
  slot _ _ := expression_slot _ _
  anchor x s hx := ⟨(a.anchor x s hx).1,
    (a.anchor x s hx).2.congr' (germ_step e r x s hx)⟩

variable (e : a.Equivalent b) (p : Align a b a b)

lemma equivalent_mix (r) : a.Equivalent (interpolate e p r) where
  f := rfl
  core _ hz := (expression_core r hz).symm
  rev _ := rfl
  germ := germ_step e r

lemma fiberLabels_mix (r x t) :
    ((interpolate e p r).profile x).mapBand t =
      lerpBand r ((a.profile x).mapBand t) ((b.profile x).mapBand t) := rfl

lemma mix_zero : interpolate e p 0 = a := Embedding.ext expression_zero

lemma mix_one : interpolate e p 1 = b := by
  apply Embedding.ext
  funext z
  by_cases hz : z ∈ range U.slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := hz
    rw [Embedding.slot, b.slot, fiberLabels_mix, lerpBand_one,
        ← (equivalent_mix e p 1).f, e.f]
  · exact ((equivalent_mix e p 1).core hz).symm.trans (e.core hz)

variable (f : c.Equivalent d) (q : Align c d c d)

lemma align_mix (r)
    (h : Align a b c d) (h' : Align c d a b) :
    Align a (interpolate e p r) c (interpolate f q r) := by
  intro x y eq
  constructor
  · exact fun l => lerpBand_lt r l ((h x y eq).mp l)
  · intro l
    rcases lt_trichotomy (a.height x) (c.height y) with hk | hk | hk
    · exact hk
    · have k : b.height x = d.height y := le_antisymm
        (not_lt.mp (mt (h' y x eq.symm).mpr (not_lt.mpr hk.le)))
        (not_lt.mp (mt (h x y eq).mpr (not_lt.mpr hk.ge)))
      exact (l.ne (congrArg₂ (lerpBand r) hk k)).elim
    · exact (l.not_gt (lerpBand_lt r hk ((h' y x eq.symm).mp hk))).elim

lemma disjointUses_mix (r) (h : Align a b c d)
    (da : Disjoint (range a.ambient.f) (range c.ambient.f))
    (db : Disjoint (range b.ambient.f) (range d.ambient.f)) :
    Disjoint (range (interpolate e p r).ambient.f) (range (interpolate f q r).ambient.f) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, l⟩
  refine disjoint_left.mp da ⟨x, bounce ?_ l.symm⟩ ⟨y, rfl⟩
  intro z w g t u he
  exact (sep r h g (Embedding.leaf_disjoint da g)
    (Embedding.leaf_disjoint db (by rwa [← e.f, ← f.f])) _ _ he).elim

end Interpolation

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open OAI.CategoryTheory.DG _root_.CategoryTheory OAI.Topology.AffinePlot Interpolation
variable {U V W : CollaredRegion}

lemma SmoothEmbedding.mix {P : OpenManifold n} {s : Set P.X} {a b : P.X → Embedding U W}
    (ha : SmoothEmbedding P s a) (hb : SmoothEmbedding P s b)
    (e : ∀ z, (a z).Equivalent (b z)) (l : ∀ z, Align (a z) (b z) (a z) (b z))
    {r : P.X → unitInterval}
    (hr : ∀ z ∈ s, SmoothGermWithin P R (fun y => (r y).1) s z) :
    SmoothEmbedding P s (fun z => interpolate (e z) (l z) (r z)) where
  equivalent _ hz _ hw :=
    ((equivalent_mix _ _ _).symm.trans (ha.equivalent _ hz _ hw)).trans (equivalent_mix _ _ _)
  fin := finite_of_kernel ha.fin hb.fin fun x y hx hy => funext fun z =>
    BandEmbedding.ext (funext fun t => by
      rw [fiberLabels_mix, fiberLabels_mix, congrFun hx z, congrFun hy z])
  germ x i hi := by
    by_cases hs : s.Nonempty
    · obtain ⟨p, hp⟩ := hs
      filter_upwards [ha.germ x i hi, hb.germ x i hi, (e p).germ x i hi]
        with t ht kt lt z hz w hw
      rw [fiberLabels_mix, fiberLabels_mix, ht z hz p hp, ht w hw p hp,
          kt z hz p hp, kt w hw p hp, lt, lerpBand_refl, lerpBand_refl]
    · exact Eventually.of_forall fun _ _ hz => (hs ⟨_, hz⟩).elim
  smooth x z hz := smoothOn_lerpBand
    ((hr _ hz).comp (A := P.prod openBand) (x := z) smoothAt_fst.smoothGermWithin hz self_mem_nhdsWithin)
    (ha.smooth _ _ hz) (hb.smooth _ _ hz) hz

lemma PiecewiseEmbedding.mix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {a b : X → Embedding U W}
    (ha : PiecewiseEmbedding a) (hb : PiecewiseEmbedding b)
    (e : ∀ z, (a z).Equivalent (b z)) (l : ∀ z, Align (a z) (b z) (a z) (b z))
    {r : X → unitInterval} (hr : IsPLMap r) :
    PiecewiseEmbedding (fun z => interpolate (e z) (l z) (r z)) := by
  unfold PiecewiseEmbedding at *
  filter_upwards [ha, hb, hr.base_change (Eventually.of_forall fun _ => trivial)]
    with p hp hq h
  obtain ⟨_, f, _, _, eq⟩ := h
  intro ρ hρ
  exact (hp ρ hρ).mix (hq ρ hρ) (fun _ => e _) (fun _ => l _)
    ((reparam_of_affine (f := r ∘ p.i) f eq ρ hρ).smooth)

variable {ι : Type}

namespace CompatibleEmbeddings.Equivalent

variable {S : ι → CollaredRegion} {a : ∀ i, BoundaryData h (S i)} {b : BoundaryData h W}
    {p q : CompatibleEmbeddings a b} (e : p.Equivalent q)

private lemma flow
    (p : CompatibleEmbeddings a b) {f : ∀ i, Embedding (S i) W}
    (h : ∀ i, (p.embeddings i).Equivalent (f i))
    (k : ∀ i j, Align (p.embeddings i) (f i) (p.embeddings j) (f j)) (y) :
    (Collar.fiberLabels a b f y).Consistent := by
  let back (l : Preimage p.embeddings y) : Preimage f y :=
    ⟨l.i, l.x, by rw [← (h _).f, l.eq]⟩
  refine (p.flow y).map back ?_ id
    (fun l m => k _ _ _ _ (l.eq.trans m.eq.symm))
    (fun _ _ => (h _).endpointMark ..)
    (fun _ => rfl)
  exact fun l => ⟨⟨l.i, l.x, by rw [(h _).f, l.eq]⟩, rfl⟩

def interpolate (r : unitInterval) : CompatibleEmbeddings a b where
  embeddings i := Interpolation.interpolate (e.g i) (e.align i i) r
  disjoint_ranges := fun {i j} h => disjointUses_mix _ _ _ _ r (e.align i j) (p.disjoint_ranges h) (q.disjoint_ranges h)
  flow := flow p
    (fun _ => equivalent_mix (e.g _) (e.align _ _) _)
    (fun i j => align_mix (e.g _) (e.align _ _) (e.g _) (e.align _ _) r (e.align i j) (e.align j i))

lemma equivalent_dub (r) : p.Equivalent (e.interpolate r) :=
  ⟨fun _ => equivalent_mix (e.g _) (e.align _ _) _,
    fun i j => align_mix (e.g _) (e.align _ _) (e.g _) (e.align _ _) r (e.align i j) (e.align j i)⟩

lemma dub_zero : e.interpolate 0 = p := ext fun _ => mix_zero (e.g _) (e.align _ _)

lemma dub_one : e.interpolate 1 = q := ext fun _ => mix_one (e.g _) (e.align _ _)

end CompatibleEmbeddings.Equivalent

variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {P : Topology.Prism}

lemma PiecewiseActive.dub {p q : P → ActivePlacement a b} (hp : PiecewiseActive p)
    (hq : PiecewiseActive q)
    (e : ∀ x, (p x).Equivalent (q x)) (r : P ⟶ Topology.Prism.interval) :
    PiecewiseActive (P := P) fun x => (e x).interpolate (r x) where
  equivalent x y := (((e x).equivalent_dub _).symm.trans (hp.equivalent x y)).trans ((e y).equivalent_dub _)
  strokes i := (hp.strokes i).mix (hq.strokes i) (fun x => (e x).g i)
    (fun x => (e x).align i i) (Topology.Prism.piecewiseLinear r)

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {ι : Type} {a : ι → BoundaryColor h} {b : BoundaryColor h}

open Expression

structure Representative (t : PlacementClass a b) where
  frame : InputLabels h ι
  placement : LabeledPlacement a b frame
  good : (ofPresentation placement).erase = t

def chooseRepresentative (t : PlacementClass a b) : Representative t := Classical.choice (by
  obtain ⟨u, rfl⟩ := t.lift
  obtain ⟨L, p, rfl⟩ := u.exists_labeledPlacement
  exact ⟨⟨L, p, rfl⟩⟩)

namespace Representative
variable {t : PlacementClass a b} (c : Representative t)

private lemma exists_rep {u : Expression a b} (e : u.erase = t) :
    ∃ q, ofPresentation q = u ∧ c.placement.Equivalent q :=
  (erase_eq.mp (c.good.trans e.symm)).matching

def rep (u : Expression a b) (e : u.erase = t) : LabeledPlacement a b c.frame :=
  (c.exists_rep e).choose

lemma expose_rep (u : Expression a b) (e : u.erase = t) : ofPresentation (c.rep u e) = u :=
  (c.exists_rep e).choose_spec.1

lemma equivalent_rep (u : Expression a b) (e : u.erase = t) :
    (c.rep u e).Equivalent c.placement :=
  (c.exists_rep e).choose_spec.2.symm

lemma activePlacement {P : Topology.Prism} {u : P → Expression a b} (h : SmoothlyRealizable u)
    (e : ∀ x, (u x).erase = t) :
    PiecewiseActive (P := P) (fun x => c.rep (u x) (e x)) := by
  apply SmoothlyRealizable.activePlacement
  · simpa only [expose_rep]
  exact fun _ _ => (c.equivalent_rep ..).trans (c.equivalent_rep ..).symm

def interpolate (u : Expression a b) (e : u.erase = t) (r : unitInterval) : Expression a b :=
  ofPresentation ((c.equivalent_rep u e).interpolate r)

lemma wind_zero (u : Expression a b) (e : u.erase = t) : c.interpolate u e 0 = u := by
  rw [interpolate, CompatibleEmbeddings.Equivalent.dub_zero, expose_rep]

lemma wind_one (u : Expression a b) (e : u.erase = t) :
    c.interpolate u e 1 = ofPresentation c.placement := by
  rw [interpolate, CompatibleEmbeddings.Equivalent.dub_one]

lemma smoothlyRealizable_wind {P : Topology.Prism} {u : P → Expression a b}
    (h : SmoothlyRealizable u) (e : ∀ x, (u x).erase = t)
    (r : P ⟶ Topology.Prism.interval) :
    SmoothlyRealizable (P := P) (fun x => c.interpolate (u x) (e x) (r x)) :=
  ⟨_, _, (c.activePlacement h e).dub (.const _) (fun _ => c.equivalent_rep ..) r, rfl⟩

lemma erase_wind (u : Expression a b) (e : u.erase = t) (r) :
    (c.interpolate u e r).erase = t :=
  (erase_eq.mpr ⟨_, _, _, rfl, (c.expose_rep u e).symm,
        ((c.equivalent_rep u e).equivalent_dub r).symm⟩).trans e

end Representative

namespace ExpressionFamily
variable {P : Topology.Prism}

def comparisonSpan (u : ExpressionFamily P a b) (r : P ⟶ Topology.Prism.interval) :
    ExpressionFamily P a b where
  erase := u.erase
  expressionAt x := (chooseRepresentative u.erase).interpolate (u.expressionAt x) (u.erase_at x) (r x)
  smoothlyRealizable := (chooseRepresentative _).smoothlyRealizable_wind u.smoothlyRealizable _ r
  erase_at _ := (chooseRepresentative _).erase_wind ..

lemma comparisonSpan_zero (u : ExpressionFamily P a b) :
    u.comparisonSpan (Topology.Prism.const _ 0) = u :=
  ExpressionFamily.ext fun _ => (chooseRepresentative _).wind_zero ..

lemma comparisonSpan_one (u v : ExpressionFamily P a b) (h : u.erase = v.erase) :
    u.comparisonSpan (Topology.Prism.const _ 1) = v.comparisonSpan (Topology.Prism.const _ 1) :=
  ExpressionFamily.ext fun _ => ((chooseRepresentative _).wind_one ..).trans
    ((congrArg (fun t => ofPresentation (chooseRepresentative t).placement) h).trans
        ((chooseRepresentative _).wind_one ..).symm)

end ExpressionFamily

universe w t
variable {A : Type t} [SubstitutionSystem.{w} A] {f : A → BoundaryColor h}

def LiftedExpression.comparisonSpan {d : SubstitutionMap f} {P : Topology.Prism} {x : TermContext A}
    {y : A}
    (t : LiftedExpression d P x y) (r : P ⟶ Topology.Prism.interval) : LiftedExpression d P x y :=
  ⟨t.term, t.realization.comparisonSpan r, t.realizes⟩

attribute [local instance low] ConstantIndex.indexedSubstitution

def PullbackColor.scrub (d : SubstitutionMap f) : TermContraction (PullbackColor.erase d) where
  colors _ c := ⟨⟨c⟩, rfl⟩
  terms p _ _ t := ⟨⟨t, ExpressionFamily.const p.unop _, (PlacementClass.erase_raw (d.term t)).symm⟩, rfl⟩
  homotopy := LiftedExpression.comparisonSpan
  pull _ _ _ _ _ := rfl
  image _ _ := rfl
  zero _ := LiftedExpression.ext rfl (ExpressionFamily.comparisonSpan_zero _)
  one u v e := LiftedExpression.ext e (ExpressionFamily.comparisonSpan_one _ _
    ((LiftedExpression.realizes u).symm.trans ((congrArg d.term e).trans (LiftedExpression.realizes v))))

end

end OAI.Geometry.Skein.Collar
