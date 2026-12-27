module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RelaxedStrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J : Type}

namespace Budget

variable (b : Budget I)

/-- Same u, zero relative size. -/
def ice : Budget I := { v := 0, T := b.u }

lemma ice_scale (i) : scale (b.ice.T i) = b.u i := max_eq_right (b.one_le_u i)

@[simp] lemma ice_u : b.ice.u = b.u := by
  funext i
  rw [u, ice_scale]
  simp [ice]

lemma ice_le : b.ice.LinLe b := by
  refine ⟨⟨Poly.const _ 0,
    ((Poly.const _ 1).add (Poly.refl _).abs).congr (fun i => ?_),
    (Poly.const _ 1).of_le' fun i => ?_⟩, by rw [ice_u]; exact .refl _⟩
  · rw [ice_scale, u, mul_div_cancel_left₀ _ (scale_pos _).ne']
  · rw [abs_of_pos (div_pos (scale_pos _) (scale_pos _)), ice_scale]
    exact (div_le_one (b.u_pos _)).mpr (b.scale_le_u _)

lemma ice_scaled {x} : ScaledModerate b.ice.v b.ice.T x ↔ ExpLin b.u x := by
  constructor
  · rintro ⟨P,h⟩
    refine ⟨|P 0|, abs_nonneg _, fun i => ?_⟩
    have hi := h i
    dsimp only at hi
    rw [ice_scale, abs_div, abs_of_pos (b.u_pos _),
      div_le_iff₀ (b.u_pos _), show b.ice.v i = 0 from rfl, abs_zero] at hi
    rw [abs_of_pos (b.u_pos i)]
    exact hi.trans (mul_le_mul (le_abs_self _) (le_add_of_nonneg_left zero_le_one)
      (b.u_pos i).le (abs_nonneg _))
  · intro h; exact b.ice.scaledModerate_of_expLin (by rwa [b.ice_u])

lemma ice_fits {m} :
    b.ice.Fits m ↔ ExpLin b.u (fun i => (Fintype.card (m i) : ℝ)) := b.ice_scaled

end Budget

namespace VP

variable {R : Type*} [Ring R] {L : Plot R} {b : Budget I} {S : I → Subring R}
  {X Y : VP L b S}

/-- Has a supported compatible exponential-size chart. -/
def Trim (X : VP L b S) : Prop :=
  ∃ p : ∀ i, Presentation (X.raw i),
    X.Compatible p ∧ (∀ i, (p i).over (S i)) ∧
    ExpLin b.u (fun i => (Fintype.card (p i).n : ℝ))

lemma trim_ice (b : Budget I) (X : VP L b.ice S) : X.Trim := by
  obtain ⟨p,h⟩ := X.has
  refine ⟨p, Licensed.compatible h, X.supported h, by rw [b.ice_u]; exact b.ice_fits.mp (X.fits h)⟩

lemma Trim.pull {c : Budget J} {T : J → Subring R} (r : J → I)
    (le : (b.comp r).LinLe c) (hS : ∀ j, S (r j) ≤ T j)
    (h : X.Trim) : ((VP.pull r le.le hS).obj X).Trim := by
  obtain ⟨p,hp,o,m⟩ := h
  exact ⟨_, hp.pull r le.le hS,
    fun j => ⟨Proj.Hom.overMono (hS j) (o _).1, Proj.Hom.overMono (hS j) (o _).2⟩,
    le.lin.trans (Lin.comp m r)⟩

lemma Trim.retract (e : Retract X Y) (h : Y.Trim) : X.Trim := by
  obtain ⟨p,hp,o,m⟩ := h
  let q i : Presentation (X.raw i) :=
    ⟨(p i).n, e.i.raw i ≫ (p i).i, (p i).p ≫ e.r.raw i, by
      rw [Category.assoc, (p i).ip_assoc, ← Hom.raw_comp, e.retract, Hom.raw_id]⟩
  refine ⟨q, ?_, fun i => ⟨(e.i.over i).comp (o i).1, (o i).2.comp (e.r.over i)⟩, m⟩
  intro t ht
  refine ⟨((good_iff_compatible hp (Licensed.compatible ht) _).mp e.r.good).congr (fun i => ?_),
    ((good_iff_compatible (Licensed.compatible ht) hp _).mp e.i.good).congr (fun i => ?_)⟩
  all_goals simp only [present, Presentation.encode, q, Category.id_comp, Category.assoc]

lemma Trim.partition {κ : Type*} [Finite κ] (k : I → κ)
    (h : ∀ j, ((VP.reindex (Subtype.val : {i // k i = j} → I)).obj X).Trim) :
    X.Trim := by
  choose p hp ho hm using h
  let q (i) : Presentation (X.raw i) := p (k i) ⟨i,rfl⟩
  have eq (j) : (fun i : {i // k i = j} => q i) = p j := by
    funext ⟨i,e⟩
    subst j
    rfl
  let s (j) := {i | k i = j}
  have c (i) : ∃ j, i ∈ s j := ⟨_, rfl⟩
  refine ⟨q, ?_, fun i => ho _ ⟨i,rfl⟩, b.ice_fits.mp ?_⟩
  · intro t ht
    constructor
    · apply Plot.Good.cover s c
      intro j
      have hv := (hp j (X.license_pull ht Subtype.val .rfl)).1
      rw [← eq] at hv
      exact hv
    · apply Plot.Good.cover s c
      intro j
      have hv := (hp j (X.license_pull ht Subtype.val .rfl)).2
      rw [← eq] at hv
      exact hv
  · apply Budget.Fits.cover s c
    intro j
    have hv := hm j
    rw [← eq] at hv
    exact (b.comp Subtype.val).ice_fits.mpr hv

variable {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

lemma Trim.total {X : Batched L b S β} (h : X.Trim) (hb : b.Batch β)
    (m : ExpLin b.u (fun i => (Fintype.card (β i) : ℝ))) :
    ((VP.total hb).obj X).Trim := by
  obtain ⟨p,hp,o,k⟩ := h
  refine ⟨fun i => Presentation.sum fun j => p ⟨i,j⟩, ?_,
    fun i => Presentation.sum_over fun j => o ⟨i,j⟩, b.ice_fits.mp ?_⟩
  · obtain ⟨t,ht⟩ := X.has
    exact Compatible.test (licensed_totalObj hb ht)
      (((hp ht).1.diag hb).congr fun i =>
        (Presentation.encode_sumMap (fun j => p ⟨i,j⟩) (fun j => t ⟨i,j⟩) (fun _ => 𝟙 _)).symm)
      (((hp ht).2.diag hb).congr fun i =>
        (Presentation.encode_sumMap (fun j => t ⟨i,j⟩) (fun j => p ⟨i,j⟩) (fun _ => 𝟙 _)).symm)
  · exact Budget.Fits.total (m := fun a => (p a).n)
      ((b.comp Sigma.fst).ice_fits.mpr k) (b.ice_fits.mpr m)

end VP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
