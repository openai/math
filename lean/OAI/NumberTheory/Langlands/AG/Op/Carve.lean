module

public import OAI.NumberTheory.Langlands.AG.Op.Ticket
import Mathlib.CategoryTheory.Limits.EpiMono

/-! # Slicing a relative expansion -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op

open Space
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)] [ProperCancel (Space k)]
  {K : Type*} [Field K]
  {X Y Z T : Space k} {f : Y ⟶ X} {α : Op f} {φ : A T →+* K}
  {I : Type} [Fintype I]

variable {q : X ⟶ T} {Ω : Op q} {d : ℤ}
  {s : T ⟶ X} {u : Z ⟶ Y} {p : Z ⟶ T}

omit [BM (Space k)] [Biv (Space k)] [ProperCancel (Space k)] in
private lemma carveSq (es : s ≫ q = 𝟙 T) (r : IsPullback u p f s) :
    u ≫ f ≫ q = p := by rw [← Category.assoc,r.w,Category.assoc,es,Category.comp_id]

def carve (Ω : Op q) (es : s ≫ q = 𝟙 T) (r : IsPullback u p f s) :
    Op (f ≫ q) →ₗ[ℚ] Op p :=
  (thenAsₗ (carveSq es r)).flip ((divide Ω es (unit T)).base r.flip)

private lemma whole_carve (h : Ω.Strong d) (rf : BRep f)
    (es : s ≫ q = 𝟙 T) (r : IsPullback u p f s) :
    carve Ω es r (Ω.thenOp α) = α.base r := by
  have rs := (h.rep.sec es).rep
  have ew : (p ≫ s) ≫ q = p := by rw [Category.assoc,es,Category.comp_id]
  let β := divide Ω es (unit T)
  change (Ω.thenAs α rfl).thenAs (β.base r.flip) (carveSq es r) = _
  rw [assoc _ _ _ h.rep rf (rs.base r.flip) _ _ r.w ew,
    ← interchange α β rf rs r r.w rfl,
    ← assoc Ω β _ h.rep rs (rf.base r) es (Category.comp_id _) _ ew]
  rw [show Ω.thenAs β es = unit T from h.then_divide rs _ _,unit_thenAs _ (rf.base r)]

variable {y : T ⟶ Y}

private lemma carve_inside (h : Ω.Strong d) (rf : BRep f)
    (es : s ≫ q = 𝟙 T) (r : IsPullback u p f s)
    (ey : y ≫ f ≫ q = 𝟙 T)
    (z : T ⟶ Z) (ez : z ≫ p = 𝟙 T) (hy : z ≫ u = y) :
    carve Ω es r (point y ey) = scale (stalk Ω s (point s es)) (point z ez) := by
  have : Mono (s ≫ q) := by rw [es]; infer_instance
  have ss := (mono_iff_isPullback s).mp (mono_of_mono s q)
  have yf : y ≫ f = s := by
    rw [← hy,Category.assoc,r.w,← Category.assoc,ez,Category.id_comp]
  have t : IsPullback z (𝟙 T) u y := .of_right
    (by rw [yf,ez]; exact ss) (hy.trans (Category.id_comp _).symm) r.flip
  have ew := h.stalk_post (h.rep.sec es) es (unit T) ss
  rw [post_id _ (.id _)] at ew
  rw [scale_point (rf.base r)]
  change (point y ey).thenAs _ (carveSq es r) = _
  rw [point_thenAs ((h.rep.sec es).rep.base r.flip) (rf.comp h.rep) _ _ _ _ t ez,base_base]
  simp only [ez,yf]
  rw [point,ew]

/-- No overlap on which an operation can survive. -/
@[expose] def Apart (x y : T ⟶ X) : Prop :=
  ∀ ⦃W : Space k⦄ (g : W ⟶ T), BRep g → g ≫ x = g ≫ y → Subsingleton (Op g)

private lemma carve_outside (rq : BRep q) (rf : BRep f)
    (es : s ≫ q = 𝟙 T) (r : IsPullback u p f s)
    (ey : y ≫ f ≫ q = 𝟙 T)
    (h : Apart (y ≫ f) s) : carve Ω es r (point y ey) = 0 := by
  obtain ⟨_,z,g,t⟩ := obtain_pb u y
  have ez : z ≫ p = g := by
    rw [← carveSq es r, ← Category.assoc, t.w,Category.assoc,ey,Category.comp_id]
  have ru := (rq.sec es).rep.base r.flip
  have hz := h g (ru.base t)
    (by rw [← Category.assoc,← t.w,Category.assoc,r.w,← Category.assoc,ez])
  change (point y ey).thenAs _ (carveSq es r) = _
  rw [point_thenAs ru (rf.comp rq) _ _ _ _ t ez,hz.elim (base _ t) 0]
  exact map_zero (postₗ ..)

variable {pts : I → (T ⟶ Y)} {e : ∀ i, pts i ≫ f ≫ q = 𝟙 T}
  {c : I → K} {J : Type} [Fintype J]

lemma Expansion.carve (h : Ω.Strong d) (rf : BRep f)
    (ha : Expansion φ (Ω.thenOp α) pts e c) (es : s ≫ q = 𝟙 T)
    (i : J ↪ I)
    (hin : ∀ j, pts (i j) ≫ f = s)
    (hout : ∀ b ∉ Set.range i, Apart (pts b ≫ f) s) :
    Ticket φ α s (fun j => pts (i j)) (fun j => c (i j) * φ (stalk Ω s (point s es))) := by
  obtain ⟨_,_,_,r⟩ := obtain_pb f s
  choose z u v using fun j => r.exists_lift _ _ ((hin j).trans (Category.id_comp _).symm)
  refine ⟨rf,_,_,_,r,z,v,u,?_⟩
  intro l hl
  rw [← whole_carve h rf es r, ha.map _ _ l hl]
  · symm
    refine Fintype.sum_of_injective i i.injective _ _ ?_ ?_
    · intro b hb
      rw [carve_outside h.rep rf _ _ _ (hout b hb), map_zero,mul_zero]
    · intro j
      rw [carve_inside h rf es r _ _ (v j) (u j), hl,mul_assoc]
  · exact fun _ _ => (scale_thenAs ((h.rep.sec es).rep.base r.flip)
      (rf.comp h.rep) (carveSq es r) ..).symm

omit [ProperCancel (Space k)] in
lemma Ticket.of_base {U : Space k} {v : Z ⟶ U} {x : T ⟶ U} {t : U ⟶ X}
    (rf : BRep f) (r : IsPullback u v f t) {y : I → (T ⟶ Z)}
    (ha : Ticket φ (α.base r) x y c) :
    Ticket φ α (x ≫ t) (fun i => y i ≫ u) c := by
  obtain ⟨_,_,_,w,z,e,g,d⟩ := ha.exists_chart
  rw [base_base] at d
  exact ⟨rf,_,_,_,w.paste_horiz r,z,e,(fun i => by rw [← Category.assoc,g]),d⟩

end OAI.NumberTheory.Langlands.AG.Op
