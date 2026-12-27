module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Vibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Channel

/-!
# Origin criterion

Final continuity argument. A local test is given, asserting a vanishing
on the pertinent events of the triples. At large ordinary degrees take
a lift to the row (Channel), and apply to the edge stamps approximating
the duration under test. Each event part lands in the sum of two
decreases (Vibration). In limit the lift lands in the limiting kernel
for this duration, hence the test passes. Then use the tail argument
(Micro) so we need no largeness assumption on width, even in nonordinary
twists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Track QSlot Refinement Common.Hodge
open scoped Cut RootOrder

variable {p : Nat.Primes}

open Filter
open scoped Topology

section
variable {C A : Type*} [Category* C] [Preadditive C]
    [Category* A] [Abelian A] [LengthInf A]
    {P : Obj C ⥤ A} [P.Additive]
    (F : Tray p Unit P) {D : Root Unit}
    (s : F.V.obj D ⟶ F.V.obj D)

private abbrev lift {D' : Root Unit} (t : F.V.obj D ⟶ F.V.obj D') :
    F.E.V.obj D ⟶ F.E.V.obj D' :=
  ObjectProperty.homMk (P.map t)

private def Caught {ℓ} (x y : Cut (Root Unit)) (d : PhaseBlock p ℓ) : Prop :=
  ∃ a b, s ≫ (F.read D ℓ).e d = a ≫ F.down D x + b ≫ F.down D y

private theorem sick {ℓ} {x y} {d : PhaseBlock p ℓ}
    (k : Caught F s x y d) :
    (F.E.read D ℓ).part d (imageSubobject (lift F s)) ≤
      F.E.slice D d x ⊔ F.E.slice D d y := by
  obtain ⟨a,b,k⟩ := k
  have eq : lift F s ≫ (F.E.read D ℓ).e d =
      lift F a ≫ F.E.down D x + lift F b ≫ F.E.down D y := by
    apply ObjectProperty.hom_ext
    change P.map s ≫ P.map ((F.read D ℓ).e d) =
      P.map a ≫ P.map (F.down D x) + P.map b ≫ P.map (F.down D y)
    rw [← P.map_comp,k,P.map_add,P.map_comp,P.map_comp]
  rw [Screen.slice,Screen.slice,← Partition.part_sup,
      ← Partition.part_idem _ _ (imageSubobject _)]
  refine Partition.part_mono _ _ ?_
  rw [Partition.part,← Subobject.image_comp,eq,← Subobject.push_top]
  refine (Subobject.push_add_le ..).trans ?_
  rw [Subobject.push_top,Subobject.push_top]
  exact sup_le_sup (imageSubobject_comp_le ..) (imageSubobject_comp_le ..)

private theorem lim_caught [F.E.Valid]
    {q w} {x y}
    (le : q ≤ w)
    (hx : Lifts F.b w x) (hy : Lifts F.b q y)
    (h : ∀ᶠ k in mesh, ∀ d, Caught F s (x k d) (y k d) d) :
    imageSubobject (P.map s) ≤ (F.E.K D q).fmap Tray.fold := by
  change imageSubobject (Tray.fold.map (lift F s)) ≤ _
  rw [← Subobject.fmap_image]
  apply Subobject.fmap_mono
  rw [← sup_eq_right.mpr (F.E.K_anti le)]
  refine ge_of_tendsto ((F.E.tendsto_K hx).sup_nhds (F.E.tendsto_K hy)) ?_
  filter_upwards [h] with k hk
  exact Partition.le_of_parts _ (fun d => (sick F s (hk d)).trans
    (sup_le_sup (F.E.slice_le_mix D (x k) d) (F.E.slice_le_mix D (y k) d)))

end

variable {U : Plain Unit}

private theorem lift_W (p : Nat.Primes) (r b : ℝ) :
    Lifts r (W₁ p b) (fun _ _ => W₂ p b) := by
  have e : W₂ p b = sprout (W₀ p b) := by
    rw [W₂,W₀,wet_window,wet_window,sprout_unary]
  rw [e, ← zoom_W]
  exact lift_zoom ..

variable {R : Realization} [R.World] (n : ℕ)
  {t : Poly p} {V : Set (Phase p)}
  {f : Cut (Duration p)}

section
variable (B : AxBlock ℝ (Option Unit))

attribute [local irreducible] QSlot

private theorem subdue {s} (hv : IsOpen V) (hf : f.val.Supported V)
    (k : LocalTest R n t B V)
    (h : Room ‖f.val‖ U)
    (hs : Sings (D := hang R.ref U) R p n B ‖f.val‖ t s) :
    imageSubobject ((poolTest R p n B).map s) ≤
      ((plate R p p n B .absolute).E.K (hang R.ref U) (pin f)).fmap Tray.fold := by
  obtain ⟨S,fol,supp⟩ := exists_supported R.b f.property hv hf
  refine lim_caught (plate R p p n B .absolute) s
    (cover f) (lift_W ..) (lift_leaf () f fol) ?_
  filter_upwards [fol.good,supp] with ℓ good here
  intro d
  rw [stamp_tab]
  have m : mass (S ℓ d).val ≤ ‖f.val‖ := by
    rw [← weight_tab,(good d).eq]
    exact (mass.monotone' ((le_abs_self _).trans (Duration.abs_le_const_norm _))).trans_eq
      (Duration.mass_const _)
  exact across_edge R p n B (S ℓ d) h m (s ≫ _) rfl ((Category.assoc ..).trans
    (stopped R p n B _ d k hs (E := S ℓ d) (good d).active.compact (here d)))

end

theorem calibration {z : ℝ} (M : Refinement R z p p) (B : AxBlock (Axis z) Unit) :
    Criterion M n B := by
  intro t V hv k f hf _
  refine micro M n B hv.measurableSet (interp M n B () t) ?_ hf
  intro f hf
  refine ⟨‖f.val‖ + ‖f.val‖ + 1, fun U u => ?_⟩
  have h : Room ‖f.val‖ U :=
    ⟨norm_nonneg _, (lt_add_one _).trans_le u⟩
  obtain ⟨g,hg⟩ := lifts M n B (interp M n B () t) h
  obtain ⟨s,m⟩ := transmits M n B h.green g
  exact quiet M n B h hg m (cover f) (subdue n B.booth hv hf k h (channel_sings M n B h hg m))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
