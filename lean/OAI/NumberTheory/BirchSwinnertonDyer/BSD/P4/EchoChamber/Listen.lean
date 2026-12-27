module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QBase
import OAI.NumberTheory.BirchSwinnertonDyer.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
# Extending external factors

## Density and intertwining

Maps between realizations are detected on the initial lattice.
At infinity this is the archimedean lattice property. At finite
places we use completeness/separatedness on compact charts; note
we must not assume an arbitrary map here admits bounded denominator!

This makes column intertwining (`Hears`) a good extension condition;
for emitted entries of a sufficiently fresh voice, extensions
intertwine all desired integral arrows.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.P3.Vol

namespace BSD.P4.EchoChamber

open Probe Probe.RAb SharedCat

attribute [local irreducible] Adic.Hat Frac.functor

variable {P : Probe.{0}} [P.Saturated]

variable {W X Y : Lat P}

def germ (X : Lat P) : (v : Place ℚ) → (X.disc ⟶ X.realize v)
  | .infinite _ => X.incl
  | .finite p => Adic.ι p.val X.disc ≫ X.unitι p

@[reassoc] lemma germ_naturality (v : Place ℚ) {f : X ⟶ Y} (hf : f.Integral) :
    germ X v ≫ f.realize v = f.disc hf ≫ germ Y v := by
  cases v with
  | infinite _ => exact (f.disc_incl hf).symm
  | finite p =>
    change (_ ≫ X.unitι p) ≫ f.adic p = _ ≫ _ ≫ Y.unitι p
    rw [Category.assoc, Lat.unitι_adic p _ hf, Adic.Hat.ι_map_assoc]

/-- A map annihilating the dense subgroup has separated image, so vanishes.
Indeed the image is still p-compact by cutting the chart along the kernel. -/
private lemma adic_zero (p : Nat.Primes) {f : X.unit p ⟶ Y.adic p}
    (hf : Adic.ι p.val X.disc ≫ f = 0) : f = 0 := by
  have : IsIso (p.val • 𝟙 (Y.adic p)) :=
    iso_nsmul_id Y (.finite p) _ p.2.pos
  have tf : Adic.TF p.val (Y.adic p) := inferInstanceAs (Mono _)
  have hc := (X.compact_unit p).kernel (Y.chart p).lc f
  have s : IsSES (kernel.ι f) (factorThruImage f) :=
    ⟨(exactPair_comp_mono_iff (image.ι f)).mp
      (by rw [image.fac]; exact .kernel _), inferInstance, inferInstance⟩
  have sep := ((X.pc_unit p).cut s hc (tf.of_mono (image.ι f))).2.separated
  have z : factorThruImage f = 0 :=
    Adic.Separated.hat_ext sep (by
      rw [← cancel_mono (image.ι f), Category.assoc, image.fac, hf, comp_zero, zero_comp])
  calc
    _ = factorThruImage f ≫ image.ι f := (image.fac _).symm
    _ = _ := by rw [z, zero_comp]

lemma germ_ext {v : Place ℚ} {f g : X.realize v ⟶ Y.realize v}
    (h : germ X v ≫ f = germ X v ≫ g) : f = g := by
  cases v with
  | infinite _ => exact Lat.incl_ext h
  | finite p =>
    change (_ ≫ X.unitι p) ≫ f = (_ ≫ X.unitι p) ≫ g at h
    rw [Category.assoc, Category.assoc] at h
    apply Frac.hom_ext (Frac.isLocal_obj _ (Y.unit p))
    exact sub_eq_zero.mp (adic_zero p (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr h))

lemma detect {v : Place ℚ} {I : Type} {A : I → Lat P} (c : ∀ i, A i ⟶ X)
    (hc : ∀ i, (c i).Integral)
    (he : ∀ {f g : X.disc ⟶ Y.realize v},
      (∀ i, (c i).disc (hc i) ≫ f = (c i).disc (hc i) ≫ g) → f = g)
    {f g : X.realize v ⟶ Y.realize v}
    (h : ∀ i, (c i).realize v ≫ f = (c i).realize v ≫ g) : f = g :=
  germ_ext (he (fun i => by rw [← germ_naturality_assoc, ← germ_naturality_assoc, h]))

lemma Console.col_ext (c : Console W X) {v : Place ℚ} {f g : X.realize v ⟶ Y.realize v}
    (h : ∀ i, (c.col i).realize v ≫ f = (c.col i).realize v ≫ g) : f = g :=
  detect _ _ c.disc_ext h

lemma Voice.Emits.comm {s : Voice W} {v : Place ℚ} {x : W.realize v ⟶ W.realize v}
    (h : s.Emits v x) {f : W ⟶ W} (hf : s.token.Tracks s.token f) :
    f.realize v ≫ x = x ≫ f.realize v := by
  rcases h with ⟨i, rfl | rfl⟩
  · exact hf.col v i
  · exact hf.row v i

namespace Console

/-- Columns suffice to deduce intertwining of any outgoing integral map. -/
lemma output (c : Console W X) {g : X ⟶ W} (hg : g.Integral) :
    ∀ᶠ s in fresh W, ∀ v x y, s.Emits v x → c.Hears v x y →
      g.realize v ≫ x = y ≫ g.realize v := by
  have h : ∀ᶠ s in fresh W, ∀ i, s.token.Tracks s.token (c.col i ≫ g) :=
    eventually_countable_forall.mpr (fun i => eventually_tracks ((c.ci i).comp hg))
  filter_upwards [h] with s t v x y hx hy
  apply c.col_ext
  intro i
  rw [← Category.assoc, ← Lat.comp_realize, hx.comm (t i), Lat.comp_realize,
    ← Category.assoc _ y, hy i, Category.assoc]

lemma intertwine (c : Console W X) (d : Console W Y) {f : X ⟶ Y} (hf : f.Integral) :
    ∀ᶠ s in fresh W, ∀ v x y z, s.Emits v x → c.Hears v x y → d.Hears v x z →
      f.realize v ≫ z = y ≫ f.realize v := by
  filter_upwards [eventually_countable_forall.mpr (fun i => d.output (d.ri i)),
    eventually_countable_forall.mpr (fun i => c.output (hf.comp (d.ri i)))]
    with s h k v x y z hx hy hz
  apply d.row_ext
  intro i
  rw [Category.assoc, ← h i v x z hx hz, ← Category.assoc, ← Lat.comp_realize,
    k i v x y hx hy, Lat.comp_realize, Category.assoc]

end Console

/-- Build a discrete map with prescribed columns. Compatibility on relations
can be checked after postcomposition with a jointly monic family. -/
lemma Console.stitch (c : Console W X) {B D : P.RAb} {J : Type}
    (d : J → (B ⟶ D))
    (ext : ∀ {K : P.RAb} {f g : K ⟶ B}, (∀ j, f ≫ d j = g ≫ d j) → f = g)
    (u : c.ports → (W.disc ⟶ B)) (v : J → (X.disc ⟶ D))
    (h : ∀ i j, u i ≫ d j = (c.col i).disc (c.ci i) ≫ v j) :
    ∃ f : X.disc ⟶ B, ∀ i, (c.col i).disc (c.ci i) ≫ f = u i := by
  let a (i) := (c.col i).disc (c.ci i)
  have : Epi (Sigma.desc a) :=
    ⟨fun _ _ eq => c.disc_ext (fun i => by
      simpa only [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc] using Sigma.ι _ i ≫= eq)⟩
  have z : kernel.ι (Sigma.desc a) ≫ Sigma.desc u = 0 := by
    apply ext
    intro j
    have e : Sigma.desc u ≫ d j = Sigma.desc a ≫ v j :=
      Sigma.hom_ext _ _ (fun i => by rw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc]; exact h i j)
    rw [Category.assoc, e, kernel.condition_assoc, zero_comp, zero_comp]
  have ses := ExactPair.kernel (Sigma.desc a)
  refine ⟨ses.desc _ z, fun i => ?_⟩
  simpa only [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc] using Sigma.ι _ i ≫= ses.g_desc _ z

namespace Console

private lemma adic_lift (p : Nat.Primes) (f : X.disc ⟶ X.unit p) :
    ∃ y : X.realize (.finite p) ⟶ X.realize (.finite p),
      germ X (.finite p) ≫ y = f ≫ X.unitι p := by
  have cp := (X.pc_unit p).complete
  let k : X.unit p ⟶ X.unit p := cp.desc f
  refine ⟨(Frac.functor (some p.val)).map k, ?_⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (Adic.ι p.val X.disc ≫ ·) (Frac.ι_map _ k)).trans
      (cp.ι_desc_assoc f _))

private lemma adic_hears_unit (c : Console W X) (p : Nat.Primes)
    (x : W.realize (.finite p) ⟶ W.realize (.finite p))
    (a : W.unit p ⟶ W.unit p) (hx : W.unitι p ≫ x = a ≫ W.unitι p)
    (hc : ∀ i j, (c.col i ≫ c.row j).realize (.finite p) ≫ x =
      x ≫ (c.col i ≫ c.row j).realize (.finite p)) :
    ∃ y, c.Hears (.finite p) x y := by
  let v := Place.finite (K := ℚ) p
  let u (i) : W.disc ⟶ X.unit p :=
    Adic.ι p.val W.disc ≫ a ≫ Adic.Hat.map p.val ((c.col i).disc (c.ci i))
  have hu (i) : u i ≫ X.unitι p = germ W v ≫ x ≫ (c.col i).realize v := by
    change (_ ≫ a ≫ _) ≫ _ = (_ ≫ W.unitι p) ≫ x ≫ (c.col i).adic p
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc _ x, hx,
      Category.assoc, Lat.unitι_adic p _ (c.ci i)]
  obtain ⟨f, hf⟩ := c.stitch (fun j => X.unitι p ≫ (c.row j).realize v)
    (by
      intro K f g h
      rw [← cancel_mono (X.unitι p)]
      exact c.row_ext (v := v) (fun j => by rw [Category.assoc, Category.assoc]; exact h j))
    u (fun j => germ X v ≫ (c.row j).realize v ≫ x)
    (by
      intro i j
      rw [← Category.assoc, hu, Category.assoc, Category.assoc,
        ← germ_naturality_assoc, ← Lat.comp_realize, ← hc, Lat.comp_realize, Category.assoc])
  obtain ⟨y, hy⟩ := adic_lift p f
  refine ⟨y, fun i => germ_ext ?_⟩
  rw [germ_naturality_assoc _ (c.ci i), hy, ← Category.assoc, hf, hu]

/-- At finite places extension is automatic, without any `Tuned`
hypothesis. After clearing, first build on discrete part to chart
using joint embeddedness under the rows. Complete, then rationalize,
then divide by the clearing factor. -/
lemma adic_hears (c : Console W X) :
    ∀ᶠ s in fresh W, ∀ p x, s.Emits (.finite p) x → ∃ y, c.Hears (.finite p) x y := by
  have h : ∀ᶠ s in fresh W, ∀ i j, s.token.Tracks s.token (c.col i ≫ c.row j) := by
    simp only [eventually_countable_forall]
    exact fun i j => eventually_tracks ((c.ci i).comp (c.ri j))
  filter_upwards [eventually_audible W, h] with s aud t p x hx
  obtain ⟨n, hn, a, ha⟩ := aud.adic p x hx
  obtain ⟨y, hy⟩ := adic_hears_unit c p (n • x) a ha
    (fun i j => by rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, hx.comm (t i j)])
  have := iso_nsmul_id X (.finite p) n hn
  refine ⟨y ≫ inv (n • 𝟙 _), fun i => ?_⟩
  rw [← cancel_mono (n • 𝟙 (X.realize (.finite p))), Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, hy i, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.comp_id]

end Console

/-!
## Playing back an external factor

Assemble a token on a ringing lattice from local entry extensions;
the arithmetic matrix comes from the archimedean extensions, and
its compatibility at the other places is tested on the columns again.
-/

namespace Console

/-- Algebraize a family of local extensions of an integral entry. -/
private lemma algebraize (c : Console W X) {m : W ⟶ W} (hm : m.Integral)
    (z : ∀ v, X.realize v ⟶ X.realize v)
    (hz : ∀ v, c.Hears v (m.realize v) (z v)) :
    ∃ f : X ⟶ X, ∀ v, z v = f.realize v := by
  let w := Place.infinite (K := ℚ) default
  let u (i) := (m ≫ c.col i).disc (hm.comp (c.ci i))
  have hu (v i) : u i ≫ germ X v = (c.col i).disc (c.ci i) ≫ germ X v ≫ z v := by
    dsimp only [u]
    rw [← germ_naturality, Lat.comp_realize, ← hz _ i, germ_naturality_assoc _ (c.ci i)]
  obtain ⟨g, hg⟩ := c.stitch (fun _ : Unit => X.incl)
    (fun h => (cancel_mono X.incl).mp (h ())) u (fun _ => germ X w ≫ z w) (fun i _ => hu w i)
  have h (v) : g ≫ germ X v = germ X v ≫ z v :=
    c.disc_ext (fun i => by rw [← Category.assoc, hg]; exact hu v i)
  refine ⟨X.ofDisc X (Ban.homOf (z w)) g (h w), fun v => germ_ext ?_⟩
  rw [germ_naturality _ (Lat.integral_ofDisc ..), Lat.ofDisc_disc, h]

lemma playback (c : Console W X) {s : Voice W} (hs : s.Audible)
    (h : ∀ v x, s.Emits v x → ∃ y, c.Hears v x y) :
    ∃ t : Token s.index X, t.Valid ∧ ∀ i, s.token.Tracks t (c.col i) := by
  choose col hc using fun v i => h v (s.token.col v i) ⟨i, Or.inl rfl⟩
  choose row hr using fun v i => h v (s.token.row v i) ⟨i, Or.inr rfl⟩
  have hmat (i j) : ∃ f : X ⟶ X, ∀ v, row v j ≫ col v i = f.realize v :=
    algebraize c (hs.integral i j) _ (fun v k => by
      rw [← Category.assoc, hr v j k, Category.assoc, hc v i k, hs.valid.cr_assoc])
  choose mat hm using hmat
  refine ⟨⟨mat, col, row⟩, ⟨fun _ _ _ => hm _ _ _, fun v => ?_⟩,
    fun i => ⟨fun _ _ => hc _ _ _, fun _ _ => hr _ _ _⟩⟩
  apply c.col_ext
  intro k
  change _ ≫ ∑ i, col v i ≫ row v i = _
  calc
    _ = (∑ i, s.token.col v i ≫ s.token.row v i) ≫ (c.col k).realize v := by
      rw [Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Category.assoc, hc v i k, Category.assoc, hr v i k, Category.assoc]
    _ = _ := by rw [hs.valid.rc, Category.id_comp, Category.comp_id]

end Console

lemma CanRing.spec (hx : CanRing W X) :
    ∀ᶠ s in fresh W, (s.play X).Valid ∧ ∀ i, s.token.Tracks (s.play X) (hx.console.col i) := by
  filter_upwards [eventually_audible W, Exists.choose_spec hx, hx.console.adic_hears]
    with s aud arch adic
  have h : ∀ v x, s.Emits v x → ∃ y, hx.console.Hears v x y := by
    rintro (p | w)
    · exact adic p
    · rw [show w = default from Subsingleton.elim ..]
      intro x hx
      obtain ⟨y, -, hy⟩ := arch x hx
      exact ⟨_, hy ()⟩
  have ht := hx.console.playback aud h
  simp only [Voice.play, _root_.dite_eq_left hx, _root_.dite_eq_left ht]
  exact ht.choose_spec

lemma CanRing.valid (hx : CanRing W X) : ∀ᶠ s in fresh W, (s.play X).Valid :=
  hx.spec.mono (fun _ h => h.1)

lemma Natural.of_integral {f : X ⟶ Y} (hx : CanRing W X) (hy : CanRing W Y)
    (hf : f.Integral) : Natural W f := by
  filter_upwards [hx.spec, hy.spec, hx.console.intertwine hy.console hf] with s a b h
  exact ⟨
    fun v i => h v (s.token.col v i) _ _ ⟨i, Or.inl rfl⟩
      (fun j => (a.2 j).col v i) (fun j => (b.2 j).col v i),
    fun v i => h v (s.token.row v i) _ _ ⟨i, Or.inr rfl⟩
      (fun j => (a.2 j).row v i) (fun j => (b.2 j).row v i)⟩

lemma play_self (W : Lat P) : ∀ᶠ s in fresh W, s.play W = s.token := by
  have hw := CanRing.self W
  filter_upwards [eventually_audible W, hw.spec, eventually_countable_forall.mpr
    (fun i => eventually_tracks (hw.console.ci i))] with s hs a b
  have col (v i) : (s.play W).col v i = s.token.col v i :=
    hw.console.col_ext (fun j => ((a.2 j).col v i).trans ((b j).col v i).symm)
  have row (v i) : (s.play W).row v i = s.token.row v i :=
    hw.console.col_ext (fun j => ((a.2 j).row v i).trans ((b j).row v i).symm)
  refine Token.ext ?_ (by funext v i; exact col v i) (by funext v i; exact row v i)
  funext i j
  apply Lat.realize_injective (.infinite default)
  dsimp only
  rw [← a.1.cr, row, col, hs.valid.cr]

/-!
## Ringing integral images

Integral maps produce discrete-epi image projections; local inclusions
are monic. Thus columns push forward and rows pull back. Archimedean
extensions pass to the image by compatibility, with cost inherited from
the target thanks to the subspace ball condition.
-/

variable {f : X ⟶ Y}

namespace Console

private def reverberate (r : Lat.Image f) (c : Console W X) (d : Console W Y)
    (hf : f.Integral) : Console W r.lat where
  ports := c.ports
  col i := c.col i ≫ r.proj
  ci i := (c.ci i).comp (r.integral_proj.mpr hf)
  taps := d.taps
  row j := r.incl ≫ d.row j
  ri j := r.integral_incl.comp (d.ri j)
  disc_ext h := by
    rw [← cancel_epi (r.proj.disc (r.integral_proj.mpr hf))]
    apply c.disc_ext
    intro i
    rw [← Category.assoc, ← Category.assoc, ← Lat.comp_disc]
    exact h i
  row_ext {v} _ _ _ h := by
    have : Mono (r.incl.realize v) := by
      rw [Lat.mono_realize_iff, ← Lat.mono_realize_iff (.infinite default)]
      exact inferInstanceAs (Mono r.incl.arch.hom)
    rw [← cancel_mono (r.incl.realize v)]
    apply d.row_ext
    intro j
    rw [Category.assoc, Category.assoc, ← Lat.comp_realize]
    exact h j

private lemma through (r : Lat.Image f) (a : X.arch ⟶ X.arch) (b : Y.arch ⟶ Y.arch)
    (h : f.arch.hom ≫ b.hom = a.hom ≫ f.arch.hom) :
    ∃ z : r.arch ⟶ r.arch, r.proj'.hom ≫ z.hom = a.hom ≫ r.proj'.hom ∧
      ∀ t, ocost z t ≤ ocost b t := by
  have s : CommSq (a.hom ≫ r.proj'.hom) r.proj'.hom r.incl'.hom (r.incl'.hom ≫ b.hom) :=
    ⟨by rw [Category.assoc, r.proj_incl_hom, r.proj_incl_hom_assoc, h]⟩
  have := strongEpi_of_epi r.proj'.hom
  have := StrongEpi.llp (f := r.proj'.hom) r.incl'.hom
  refine ⟨Ban.homOf s.lift, s.fac_left, fun t => ?_⟩
  rw [Ban.ocost_preimage, Ban.ocost_preimage, r.ball_eq, r.ball_eq]
  rw [← Part.preimage_comp, Ban.homOf_hom, s.fac_right, Part.preimage_comp]
  exact h_preimage_le ..

end Console

lemma Resonates.image {I : Type} [Countable I] {u : I → ℝ}
    {F G : I → Lat P} {f : ∀ i, F i ⟶ G i}
    (r : ∀ i, Lat.Image (f i)) (hs : Resonates W u F) (ht : Resonates W u G)
    (hf : ∀ i, (f i).Integral) : Resonates W u (fun i => (r i).lat) := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨d, hd⟩ := ht
  refine ⟨fun i => Console.reverberate (r i) (c i) (d i) (hf i), ?_⟩
  filter_upwards [hc, hd, eventually_countable_forall.mpr
    (fun i => (c i).intertwine (d i) (hf i))] with s h k p x hx
  obtain ⟨a, -, ha⟩ := h x hx
  obtain ⟨b, wb, hb⟩ := k x hx
  choose z hz wz using fun i => Console.through (r i) (a i) (b i)
    (p i _ x _ _ hx (ha i) (hb i))
  refine ⟨z, wb.of_ocost_le wz, ?_⟩
  intro i j
  change ((c i).col j ≫ (r i).proj).realize _ ≫ _ =
    x ≫ ((c i).col j ≫ (r i).proj).realize _
  rw [Lat.comp_realize, Category.assoc]
  have e : (r i).proj.realize (.infinite default) ≫ (z i).hom =
    (a i).hom ≫ (r i).proj.realize (.infinite default) := hz i
  rw [e, ← Category.assoc, ha i j, Category.assoc]

end BSD.P4.EchoChamber

end OAI.NumberTheory.BirchSwinnertonDyer
