module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Mast

/-!
# Banach gauge on the extension by coherent families
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open _root_.CategoryTheory CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

open P3.Spec BSDSpec.Ports

variable {P Q : Probe.{0}} [P.Saturated] [Q.Saturated] {F : P.C ⥤ Q.C}
variable {D : Plaza}

/-- The Alphabet over the source site; target site and comparison. -/
structure Race (D : Plaza) {P Q : Probe.{0}} [P.Saturated] [Q.Saturated] (F : P.C ⥤ Q.C)
    extends Mast D P where
  B : Q.Stone
  way : Way F

namespace Race

variable (d : Race D F)

abbrev M : Alphabet D := pen d.B (d.deck ⋙ d.way.air)

variable {k : Type} [RCLike k] {X Y : D.Δ} {U V : P.C} {R T : Q.C}

lemma entropy (X) :
    d.L.S.entropy (d.L.F.obj X) = d.M.S.entropy (d.M.F.obj X) :=
  (site_entropy d.A (d.deck.obj X)).trans
    ((d.way.air_entropy _).trans (site_entropy d.B _).symm)

def peek (x : Sec d.M X T) (a : F.obj U ⟶ T) : Sec d.L X U :=
  Family.atMap (X := (d.deck.obj X).toPre) x a

lemma peek_res (x : Sec d.M X T) (c : R ⟶ T) (a : F.obj U ⟶ R) :
    d.peek (res d.M c x) a = d.peek x (a ≫ c) := rfl

lemma res_peek (x : Sec d.M X T) (a : F.obj U ⟶ T) (f : V ⟶ U) :
    res d.L f (d.peek x a) = d.peek x (F.map f ≫ a) :=
  Family.stable (X := (d.deck.obj X).toPre) x f a

def short (X U) : Sec d.M X (F.obj U) ≃+ Sec d.L X U where
  toEquiv := Equiv.ofBijective (fun x => d.peek x (𝟙 _))
    (d.way.counit_bijective (pale (d.deck.obj X)) U)
  map_add' _ _ := rfl

lemma short_res (x : Sec d.M X T) (a : F.obj U ⟶ T) :
    d.short X U (res d.M a x) = d.peek x a := by
  change d.peek x (𝟙 _ ≫ a) = _
  rw [Category.id_comp]

def hold (X U) := (d.short X U).symm

lemma held (x : Sec d.L X U) : d.short X U (d.hold X U x) = x :=
  (d.short X U).apply_symm_apply x

lemma restrict (a : V ⟶ U) (x : Sec d.L X U) :
    d.hold X V (res d.L a x) = res d.M (F.map a) (d.hold X U x) := by
  apply (d.short X V).injective
  rw [held, short_res]
  have h := d.res_peek (d.hold X U x) (𝟙 _) a
  rw [Category.comp_id] at h
  change res d.L a (d.short X U _) = _ at h
  rwa [held] at h

lemma natural (f : X ⟶ Y) (x : Sec d.L X U) :
    d.hold Y U (readout d.L f x) = readout d.M f (d.hold X U x) := by
  apply (d.short Y U).injective
  rw [held]
  exact congrArg (readout d.L f) (d.held x).symm

variable (G : BanGauge d.L k X)

def gust (r : ℝ) (x : Sec d.M X T) : Prop :=
  ∀ U (a : F.obj U ⟶ T), G.ball r (d.peek x a)

lemma gust_res (c : R ⟶ T) {r} {x : Sec d.M X T} (h : d.gust G r x) :
    d.gust G r (res d.M c x) :=
  fun _ a => h _ (a ≫ c)

lemma gust_short (r : ℝ) (x : Sec d.M X (F.obj U)) :
    d.gust G r x ↔ G.ball r (d.short X U x) := by
  refine ⟨fun h => h _ (𝟙 _), fun h V a => ?_⟩
  obtain ⟨s, hs, k⟩ := loc_sieve _ (d.way.loc_lift a)
  refine G.local_ _ _ _ hs fun _ f hf => ?_
  obtain ⟨g, e⟩ := k _ _ hf
  rw [res_peek, e, ← Category.comp_id (F.map g), ← res_peek]
  exact G.restrict g h

lemma gust_hold (r : ℝ) (x : Sec d.L X U) :
    d.gust G r (d.hold X U x) ↔ G.ball r x := by rw [gust_short, held]

lemma exhaust (x : Sec d.M X T) :
    Loc (U := T) (fun c => ∃ r, d.gust G r (res d.M c x)) := by
  apply d.way.test
  · rintro R c ⟨r, hr⟩ S b
    exact ⟨r, fun U a => by rw [peek_res, ← Category.assoc, ← peek_res]; exact hr ..⟩
  · intro U a
    obtain ⟨s, hs, j⟩ := G.exhaust (d.peek x a)
    apply (show Loc (fun f => s f) from hs).mono
    intro V f hf
    obtain ⟨r, hr⟩ := j _ _ hf
    exact ⟨r, by rwa [gust_short, short_res, ← res_peek]⟩

def EndAt (r : ℕ → ℝ) (x : ℕ → Sec d.L X U) (y : Sec d.L X U) : Prop :=
  ∀ n, ∀ s > (∑' k, r (n+k)), G.ball s (y - x n)

lemma unique_end (r : ℕ → ℝ) (x : ℕ → Sec d.L X U) {y z}
    (hy : d.EndAt G r x y) (hz : d.EndAt G r x z) : y = z := by
  refine sub_eq_zero.mp (G.nonpos _ le_rfl ((G.closed ..).mpr fun s hs => ?_))
  have hp := half_pos hs
  obtain ⟨n, hn⟩ := ((tendsto_sum_nat_add r).eventually (gt_mem_nhds hp)).exists
  have hh : (∑' k, r (n+k)) < s/2 := by simp_rw [add_comm n]; exact hn
  rw [← sub_sub_sub_cancel_right y z (x n), sub_eq_add_neg, ← add_halves s]
  exact G.add hp.le hp.le (hy n _ hh) (G.neg (hz n _ hh))

def hoist : BanGauge d.M k X where
  scalar := G.scalar
  ball r := d.gust G r
  restrict c _ h := d.gust_res G c h
  zero r _ _ _ := G.zero r _
  nonpos _ h hy := Family.ext (by funext; exact G.nonpos _ h (hy ..))
  neg h _ _ := G.neg (h ..)
  add hr hs h j _ _ := G.add hr hs (h ..) (j ..)
  scale c _ _ _ h _ _ := G.scale c (h ..)
  closed r _ _ := ⟨fun h s hs _ _ => (G.closed ..).mp (h ..) s hs,
    fun h _ _ => (G.closed ..).mpr fun s hs => h s hs ..⟩
  exhaust x := loc_sieve _ (d.exhaust G x)
  local_ r _ x s hs j U a := by
    have l : Loc (fun c => s c) := hs
    obtain ⟨t, ht, ht'⟩ := loc_sieve _ (d.way.loc_down (l.res a))
    refine G.local_ _ _ _ ht fun _ f hf => ?_
    rw [res_peek, ← short_res]
    exact (d.gust_short ..).mp (j _ _ (ht' _ _ hf))
  complete {T} x r hr summ h := by
    have sol U (a : F.obj U ⟶ T) :
        ∃ y, d.EndAt G r (fun n => d.peek (x n) a) y :=
      G.complete _ _ hr summ (fun n => h n U a)
    choose y hy using sol
    refine ⟨(⟨y _, ?_⟩ : Family F (d.deck.obj X).toPre T), fun n s hs U a => hy U a n s hs⟩
    intro U V f a
    refine d.unique_end G _ _ (fun n s hs => ?_) (hy V _)
    rw [← res_peek]
    convert G.restrict f (hy U a n s hs) using 2
    exact (map_sub ..).symm

end Race

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
