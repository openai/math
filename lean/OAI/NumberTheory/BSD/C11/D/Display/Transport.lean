module

public import OAI.NumberTheory.BSD.C11.D.Display.Render
public import OAI.NumberTheory.BSD.C11.D.Grid.Rank
import OAI.NumberTheory.BSD.C11.D.Random.Row
import OAI.NumberTheory.BSD.Cat.Mat.Matrix

/-!
# Transporting rendered rows

Generic lemmas to track tests under maps of codes. In particular:
* pole insertion,
* moving origin,
* covers with a scalar matrix splitting the fibers.
-/

public section
set_option autoImplicit false
noncomputable section
open Function OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C11

variable {C : Stage} {V : C.Obj} {ι S I T T' P : Type}
attribute [local instance 10000] Submodule.module

section
variable {k : Type} [Field k]

lemma Code.finite_range_finrank (L : Code k I T) :
    (Set.range fun i => Module.finrank k (L i)).Finite := by
  obtain ⟨J,hJ⟩ := L.detect
  apply (Set.finite_Iic (Module.finrank k (J → k))).subset
  rintro _ ⟨i,rfl⟩
  exact LinearMap.finrank_le_finrank_of_injective (Detects.injective hJ i)

lemma Grid.vol_le_sum [Fintype P] (g : Grid k I V)
    (L : P → Code k I T) (L' : Code k I T')
    (h : ∀ i, Module.finrank k (L' i) ≤ ∑ p, Module.finrank k (L p i)) :
    (g.obj L').vol ≤ ∑ p, (g.obj (L p)).vol := by
  let a i := (Module.finrank k (L' i), fun p => Module.finrank k (L p i))
  have ha : (Set.range a).Finite := by
    apply (L'.finite_range_finrank.prod
      (Set.Finite.pi' fun p => (L p).finite_range_finrank)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨i,rfl⟩, fun _ => ⟨i,rfl⟩⟩
  let := ha.fintype
  rw [g.vol_of_partition L' (Set.rangeFactorization a) (fun x => x.val.1) (fun _ => rfl)]
  simp_rw [fun p => g.vol_of_partition (L p) (Set.rangeFactorization a)
    (fun x => x.val.2 p) (fun _ => rfl)]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (g.weight_nonneg _)
  rcases x with ⟨_, i, rfl⟩
  exact_mod_cast h i

end

namespace D

/-- Constraint through every fiber, testing all elements (not a statement
about elements in an infinite meet; it implies the corresponding cut
identity even if intersections do not represent meets). -/
private def respects [Fintype P] (A : P → Row T V) (B : Row T' V)
    (F : C.pi (fun p => (A p).W) ⟶ₒ B.W) (r : T' → T) : Prop :=
  ∀ (U : T → V.Cut) (v),
    (∀ t', B.eval t' (F v) ∈ U (r t')) ↔ (∀ p t, (A p).eval t (v p) ∈ U t)

private lemma len_respects [C.Full] [Fintype P] (A : P → Row T V) (B : Row T' V)
    (F : C.pi (fun p => (A p).W) ⟶ₒ B.W) (r : T' → T)
    (hex : ∀ p (v : (A p).W), (∀ t, (A p).eval t v = 0) → v = 0)
    (hvol : B.W.vol ≤ ∑ p, (A p).W.vol)
    (hF : respects A B F r)
    (U : T → V.Cut) :
    len (B.sec fun t' => U (r t')) = ∑ p, len ((A p).sec U) := by
  have hinj : Injective F := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext p
    apply hex
    exact (hF (fun _ => ⊥) v).mp (by simp [hv]) p
  have htop : F.range = ⊤ := by
    apply eq_of_len le_top
    rwa [Hom.range, Hom.len_map_of_injective hinj, len_top, len_top, vol_pi]
  have he : F.comap (B.sec fun t' => U (r t')) = Cut.pi fun p => (A p).sec U := by
    apply le_antisymm
    · suffices h : ∀ p, (eval _ p).map (F.comap (B.sec fun t' => U (r t'))) ≤ (A p).sec U from
        fun _ hv => Cut.mem_pi.mpr fun p => Hom.map_le.mp (h p) hv
      refine fun p => (A p).le_sec.mpr fun t => Hom.map_le.mpr ?_
      intro _ hw
      obtain ⟨v,hv,rfl⟩ := Hom.mem_map.mp hw
      exact (hF U v).mp (fun t' => Hom.map_le.mp (B.image_le _ t') hv) p t
    · refine (F.gc _ _).mp (B.le_sec.mpr fun t' => Hom.map_le.mpr ?_)
      intro _ hw
      obtain ⟨v,hv,rfl⟩ := Hom.mem_map.mp hw
      exact (hF U v).mpr (fun p t =>
        Hom.map_le.mp ((A p).image_le U t) (Cut.mem_pi.mp hv p)) t'
  rw [← Cut.len_pi, ← he, ← Hom.len_map_of_injective hinj, F.map_comap, htop, top_inf_eq]

namespace Display

variable (g : Display V ι S) {Y : V.Cut}

lemma scal_mem {v : V} (c : Kalg) (h : v ∈ Y) : g.scal.map V c v ∈ Y := by
  rw [show v = Y.incl ⟨v, h⟩ from rfl, ← g.scal.comm_apply]
  exact Cut.incl_mem ..

lemma scal_mem_iff {v : V} {c : Kalg} (h : c ≠ 0) : g.scal.map V c v ∈ Y ↔ v ∈ Y := by
  refine ⟨fun h' => ?_, g.scal_mem c⟩
  simpa [← Hom.mul_apply, ← map_mul, h] using g.scal_mem c⁻¹ h'

private lemma scal_matrix_reflect [Fintype P] [DecidableEq P]
    {M : Matrix P P Kalg} (h : IsUnit M)
    (v : C.copies P V) (h' : ∀ i, (∑ j, g.scal.map V (M i j) (v j)) ∈ Y)
    (p : P) : v p ∈ Y := by
  let w := V.matrix (g.scal.map V) M v
  have hw (i) : w i ∈ Y := by simpa [w, matrix_apply] using h' i
  obtain ⟨N,rfl⟩ := h
  have he : V.matrix (g.scal.map V) (N⁻¹ : (Matrix P P Kalg)ˣ) w = v := by
    unfold w
    rw [← Hom.comp_apply, ← matrix_mul, Units.inv_mul, matrix_one]
    rfl
  rw [← he, matrix_apply]
  exact sum_mem (S := Y.sg) fun i _ => g.scal_mem _ (hw i)

variable {x : T → ι → Tors} {x' : T' → ι → Tors}

/-- Cover comparison. Each code downstairs maps to the code upstairs
by pullback and multiplication by a scalar function. On fibers the
scalar matrix admits an invertible submatrix. If dimensions permit,
this is an isomorphism, and tests also correspond. -/
lemma len_cover [C.Full] [Fintype P] [DecidableEq P]
    (L : P → Code Kalg (Site ι S) T) (L' : Code Kalg (Site ι S) T')
    (r : T' → T) (a : P → T' → Kalg)
    (hx : ∀ t', x' t' = x (r t'))
    (hin : ∀ p i s, s ∈ L p i → (fun t' => a p t' * s (r t')) ∈ L' i)
    (hu : ∀ t, ∃ f : P → T', (∀ j, r (f j) = t) ∧
      IsUnit (Matrix.of fun j p => a p (f j)))
    (hdim : ∀ i, Module.finrank Kalg (L' i) ≤ ∑ p, Module.finrank Kalg (L p i))
    (U : T → V.Cut) :
    len ((g.render L' x').sec fun t' => U (r t')) =
      ∑ p, len ((g.render (L p) x).sec U) := by
  let f (p : P) := restrictMap (L := L p) (L' := L') r (fun _ => a p)
    (fun i s => hin p i _ s.prop)
  let F := Hom.descPi fun p => g.grid.map (L p) L' (f p)
  apply len_respects _ _ F
  · intro p v hv
    exact g.render_ext _ _ fun t => by rw [hv, map_zero]
  · exact g.grid.vol_le_sum L L' hdim
  intro Y v
  have he (t') : (g.render L' x').eval t' (F v) =
      ∑ p, g.scal.map V (a p t') ((g.render (L p) x).eval (r t') (v p)) := by
    unfold F
    rw [Hom.descPi_apply, map_sum]
    exact Finset.sum_congr rfl fun p _ =>
      g.render_eval_map_scalar (f p) (hx t') (fun _ _ => rfl) _
  simp_rw [he]
  constructor
  · intro h p t
    obtain ⟨u,hr,hM⟩ := hu t
    refine g.scal_matrix_reflect hM
      (fun j => (g.render (L j) x).eval t (v j)) (fun j => ?_) p
    simpa only [hr, Matrix.of_apply] using h (u j)
  · exact fun h t' => sum_mem (S := (Y (r t')).sg) fun p _ => g.scal_mem _ (h p _)

variable {L L' : Code Kalg (Site ι S) T}

/-- Pole insertion for multiplication by a scalar with one zero.
Sitewise hypotheses: inclusion, injection and filling the kernel. -/
lemma pole (z : T) (c : T → Kalg)
    (hc : ∀ t, c t = 0 ↔ t = z)
    (hin : ∀ i s, s ∈ L i → c * s ∈ L' i)
    (hinj : ∀ i s, s ∈ L i → c * s = 0 → s = 0)
    (hout : ∀ i s, s ∈ L' i → s z = 0 → ∃ s' ∈ L i, c * s' = s) :
    ∃ F, Row.IsEmbedding (g.render L x) (g.render L' x) id {z}ᶜ F ∧
      F.range = ((g.render L' x).eval z).ker := by
  let f := restrictMap (L := L) (L' := L') id (fun _ => c)
    (fun i s => hin i _ s.prop)
  let F := g.grid.map L L' f
  have hF (t : T) (v : g.grid.obj L) :
      (g.render L' x).eval t (F v) =
        g.scal.map V (c t) ((g.render L x).eval t v) :=
    g.render_eval_map_scalar f rfl (fun _ _ => rfl) v
  have zeroF (v) : (g.render L' x).eval z (F v) = 0 := by
    simp [hF, (hc z).mpr rfl]
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine g.grid.map_injective L L' f (fun i => ?_)
    rw [injective_iff_map_eq_zero]
    intro s hs
    exact Subtype.ext (hinj i _ s.prop (congrArg Subtype.val hs))
  · intro t ht Y
    ext v
    simp only [Hom.mem_comap, id_eq, hF]
    exact g.scal_mem_iff (fun h => ht ((hc t).mp h))
  · intro t ht
    have : t = z := not_not.mp ht
    exact this ▸ zeroF
  ext v
  rw [Hom.mem_range, Hom.mem_ker]
  constructor
  · rintro ⟨w, rfl⟩
    exact zeroF w
  intro hv
  let B : Code Kalg (Site ι S) Unit :=
    ⟨fun _ => ⊤, .intro Finset.univ
      (fun _ _ _ h => funext fun _ => h _ (Finset.mem_univ _))⟩
  let e (i) : L' i →ₗ[Kalg] B i :=
    { toFun := fun s => ⟨fun _ => s.val z, trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hex i : Exact (f i) (e i) := by
    intro s
    constructor
    · intro hs
      obtain ⟨s', hs', eq⟩ := hout i _ s.prop (congrFun (congrArg Subtype.val hs) ())
      exact ⟨⟨s',hs'⟩, Subtype.ext eq⟩
    · rintro ⟨s',rfl⟩
      refine Subtype.ext (funext fun _ => ?_)
      exact show c z * s'.val z = 0 from by simp [(hc z).mpr rfl]
  apply (g.grid.map_exact L L' B f e hex v).mp
  apply g.render_ext B (fun _ => x z)
  intro t
  rw [g.render_eval_map_scalar (x := x) (t := z) (c := 1)
    e rfl (fun _ s => (one_mul (s.val z)).symm), hv, map_zero, map_zero]

/-- Moving the origin, usually via translation of the argument. -/
lemma move_embed {x' : T → ι → Tors} (b : ι → Tors)
    (r : T → T) (hr : Surjective r) (c : T → Kalg)
    (hc : ∀ t, c t ≠ 0) (hx : ∀ t, x' t = b + x (r t))
    (hin : ∀ i s, s ∈ L (Site.move b i) → c * (s ∘ r) ∈ L' i) :
    ∃ F, Row.IsEmbedding (g.render L x) (g.render L' x') r Set.univ F := by
  obtain ⟨F,hF⟩ := g.render_compare (L := L) (L' := L') b r c hx
    (fun i s => hin i _ s.prop)
  refine ⟨F, ?_, ?_, fun _ h => (h trivial).elim⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    apply g.render_ext L x
    intro t
    obtain ⟨t,rfl⟩ := hr t
    rw [map_zero]
    apply (g.scal_mem_iff (Y := ⊥) (hc t)).mp
    rw [← hF, hv, map_zero]
    rfl
  · intro t _ Y
    ext v
    simp only [Hom.mem_comap, hF]
    exact g.scal_mem_iff (hc t)

/-- Raw criterion avoids ever replacing an infinite meet by set
intersection; only the easy containment is needed. -/
private lemma thru_eval [C.Full] {v : g.grid.obj L}
    (h : v ∈ (g.render L x).thru Y) (t : T) :
    (g.render L x).eval t v ∈ Y :=
  Hom.map_le.mp (Row.map_eval_thru_le ..) h

/-- Thru length is monotone in codes; only the sector supporting the cut
matters. -/
lemma len_thru_mono [C.Full] {J : Set S}
    (hY : Y ≤ g.sector J)
    (hin : ∀ i, i.1 ∈ J → L i ≤ L' i) :
    len ((g.render L x).thru Y) ≤ len ((g.render L' x).thru Y) := by
  let a (i : Site ι S) : Kalg := J.indicator (fun _ => 1) i.1
  let f := restrictMap (L := L) (L' := L') id (fun i _ => a i)
    (fun i s => by
      change (a i) • s.val ∈ _
      by_cases h : i.1 ∈ J
      · exact Submodule.smul_mem _ _ (hin i h s.prop)
      · simp [a, h])
  let F := g.grid.map L L' f
  have eval (t) (v) (hv : v ∈ (g.render L x).thru Y) :
      (g.render L' x).eval t (F v) = (g.render L x).eval t v := by
    unfold F
    rw [g.render_eval_map (x := x) (t := t) (a := a)
      f rfl (fun _ _ => rfl)]
    exact g.mem_sector.mp (hY (g.thru_eval hv t))
  have ker : (g.render L x).thru Y ⊓ F.ker = ⊥ := by
    apply le_bot_iff.mp
    rintro v ⟨hv, hv'⟩
    apply g.render_ext L x
    intro t
    rw [← eval _ _ hv, Hom.mem_ker.mp hv', map_zero, map_zero]
  rw [← F.rank ((g.render L x).thru Y), ker, Cut.len_bot, add_zero]
  refine len_mono ((g.render L' x).le_thru.mpr fun t => Hom.map_le.mpr ?_)
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Hom.mem_map.mp hw
  rw [eval _ _ hv]
  exact g.thru_eval hv t

open Classical in
private def restrictSector (J : Set S) (L : Code Kalg (Site ι S) T) :
    Code Kalg (Site ι S) T :=
  L.sub (fun i => if i.1 ∈ J then L i else ⊥) (fun _ => by split <;> simp)

private lemma restrictSector_apply {J : Set S} [DecidablePred (· ∈ J)] (i) :
    restrictSector J L i = if i.1 ∈ J then L i else ⊥ := by
  unfold restrictSector Code.sub
  by_cases h : i.1 ∈ J <;> simp [h]

private lemma len_thru_restrict [C.Full] {J : Set S} (hY : Y ≤ g.sector J) :
    len ((g.render L x).thru Y) =
      len ((g.render (restrictSector J L) x).thru Y) := by
  classical
  apply le_antisymm <;> apply g.len_thru_mono hY <;>
    intro i hi <;> simp [restrictSector_apply,hi]

private lemma thru_sector_support [C.Full] {J : Set S}
    (hL : ∀ i, i.1 ∉ J → L i = ⊥) :
    (g.render L x).thru (g.sector J) = ⊤ := by
  refine top_le_iff.mp ((g.render L x).le_thru.mpr fun t =>
    Hom.map_le.mpr (fun v hv => ?_))
  clear hv
  rw [render_eval, g.mem_sector, ← Hom.mul_apply, ← g.shift_mul_proj, Hom.mul_apply]
  congr 1
  induction v using g.grid.induction L with
  | col s y =>
    rw [Grid.eval_col, grid_act, proj, ← Hom.mul_apply, ← map_mul]
    congr 2
    funext i
    by_cases h : i.1 ∈ J
    · simp [h]
    · have hm := (s i).prop
      have e : (s i).val = 0 := Submodule.mem_bot Kalg |>.mp
        ((le_of_eq (hL i h)) hm)
      simp [Code.coeff, e]
  | add _ _ a b => simp only [map_add, a, b]

lemma weight_eq (J : Set S) :
    g.grid.weight (Prod.fst ⁻¹' J) = len (g.sector J) := by
  unfold Grid.weight Grid.proj sector proj
  rw [grid_act]
  have e : (Prod.fst ⁻¹' J : Set (Site ι S)).indicator (1 : Site ι S → Kalg) =
      fun i => J.indicator (fun _ => 1) i.1 := by
    funext i
    by_cases h : i.1 ∈ J <;> simp [Set.indicator,h]
  rw [e]

/-- Sector RR reduces to dimension of scalar codes. -/
lemma len_thru_sector [C.Full] [Fintype S] (J : Set S) (d : S → ℝ)
    (h : ∀ i, i.1 ∈ J → Module.finrank Kalg (L i) = d i.1) :
    len ((g.render L x).thru (g.sector J)) =
      ∑ s, J.indicator (fun j => d j * len (g.sector {j})) s := by
  classical
  have h' i : Module.finrank Kalg (restrictSector J L i) = J.indicator d i.1 := by
    rw [restrictSector_apply]
    by_cases hi : i.1 ∈ J
    · rw [ite_eq_left hi]
      simpa [hi] using h i hi
    · rw [ite_eq_right hi]
      simp [hi]
  rw [g.len_thru_restrict le_rfl,
      g.thru_sector_support (fun i h => by simp [restrictSector_apply,h])]
  change (g.grid.obj _).vol = _
  rw [g.grid.vol_of_partition_real _ Prod.fst _ h']
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ J
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, ← g.weight_eq]; rfl
  · simp [hs]

/-- Multiplying by a function of tuple and argument, common on the
summands in a sector. -/
lemma len_thru_common [C.Full] {J : Set S}
    (hY : Y ≤ g.sector J)
    (hstable : ∀ f, (g.ρ (f ∘ Prod.snd)).Stable Y)
    (a : (ι → Tors) → T → Kalg)
    (hin : ∀ i, i.1 ∈ J → ∀ s, s ∈ L i → a i.2 * s ∈ L' i)
    (hinj : ∀ i, i.1 ∈ J → ∀ s, s ∈ L i → a i.2 * s = 0 → s = 0) :
    len ((g.render L x).thru Y) ≤ len ((g.render L' x).thru Y) := by
  classical
  rw [g.len_thru_restrict hY]
  let B := restrictSector J L
  have hB i s (hs : s ∈ B i) : a i.2 * s ∈ L' i ∧ (a i.2 * s = 0 → s = 0) := by
    unfold B at hs
    rw [restrictSector_apply] at hs
    by_cases h : i.1 ∈ J
    · rw [ite_eq_left h] at hs
      exact ⟨hin i h _ hs, hinj i h _ hs⟩
    · rw [ite_eq_right h, Submodule.mem_bot] at hs
      simp [hs]
  let f := restrictMap (L := B) (L' := L') id (fun i => a i.2)
    (fun i s => (hB i _ s.prop).1)
  have hinjf i : Injective (f i) := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    exact Subtype.ext ((hB i _ s.prop).2 (congrArg Subtype.val hs))
  rw [← Hom.len_map_of_injective (g.grid.map_injective _ _ f hinjf)]
  refine len_mono ((g.render L' x).le_thru.mpr fun t => Hom.map_le.mpr ?_)
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Hom.mem_map.mp hw
  rw [g.render_eval_map (x := x) (t := t) (a := fun i => a i.2 t) f rfl (fun _ _ => rfl)]
  exact Hom.map_le.mp (hstable (fun p => a (p + -x t) t)) (g.thru_eval hv t)

end Display
end D
end OAI.NumberTheory.BSD.C11
