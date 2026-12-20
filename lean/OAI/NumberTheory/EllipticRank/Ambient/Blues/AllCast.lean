module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Louder
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Chorister

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

variable {I : NSA.Obj.{0}} [z.G.Small I] {u : I → Slot}

omit [Spectrum.WAPI] in
lemma x_dim_sum (lu : Legal u) (h : ∀ i, z.Lamp (u i)) :
    (Πₕ i, z.X (u i)).dim = z.base.unit * Scale.sum (fun i => z.G.res (u i).mu) := by
  rw [HX.Obj.dim_pi (fun i => z.X (u i)), ←Scale.sum_mul _
    (Scale.legal_res_of_mod (by legal) (fun i => z.size_mod (z.size_mu (h i).1)))]
  exact congrArg _ (funext fun i => z.sheet_dim (h i).mu)

variable (lu : Legal u) (h : ∀ i, z.Lamp (u i))
    (sep : ∀ i j, i ≠ j → (u i).Apart (u j))
    (hx : z.cfg.Strip x)
include lu h sep hx

lemma reach_only [HFinite I] (reach : x ≤ hsum (fun i => (u i).mu))
    (p : (z.V x).El ⊤) (kill : ∀ i, z.ev (u i) x p = 0) : p = 0 := by
  apply z.note_injective
  rw [note_zero]
  apply z.detect_all lu (fun i => (h i).1) sep (z.fits hx) (z.fits hx)
    reach (z.note_axis p hx)
  intro i
  have m := Hom.pair_mem_graph.mpr (kill i)
  rw [ev,z.pair_sub,z.cast_zone (h i) hx z.handy_one,note_zero] at m
  exact m

lemma reach_rank [HFinite I] (hy : z.cfg.Strip y) (le : x ≤ y)
    (reach : x ≤ hsum (fun i => (u i).mu)) :
    z.base.unit * z.G.res x ≤ (Hom.pi (fun i => z.ev (u i) y)).rank := by
  let f := Hom.pi (fun i => z.ev (u i) y)
  let g := z.louder hx hy le
  have k : (f.comp g).Injective := by
    rw [Hom.injective_iff]
    intro p e
    apply z.reach_only lu h sep hx reach
    intro i
    rw [←z.ev_louder hx hy le (h i), ←Hom.eval_pi (f := fun i => z.ev (u i) y),
      ←Hom.comp_apply,e,El.eval_zero]
  rw [←z.sheet_dim hx,←k.rank,Hom.rank,Hom.range,Hom.image_comp]
  exact Sub.dim_mono (f.image_mono le_top)

/-- Exact min formula for rank of joint evaluation. In `reach_rank` get lower bound
 via injectivity on a narrower section (`reach_only` via `detect_all`). -/
lemma concert :
    (Hom.pi (fun i => z.ev (u i) x)).range.dim =
      z.base.unit * min (z.G.res x) (Scale.sum (fun i => z.G.res (u i).mu)) := by
  rw [mul_min_of_nonneg _ _ z.unit_pos.le]
  apply le_antisymm
  · rw [←z.sheet_dim hx,←z.x_dim_sum lu h]
    exact le_min (Hom.rank_le_left _) (Hom.rank_le_right _)
  let := z.G.small_hFinite I
  rcases le_total x (hsum (fun i => (u i).mu)) with a|a
  · exact (min_le_left ..).trans (z.reach_rank lu h sep hx hx le_rfl a)
  apply (min_le_right ..).trans
  rw [Scale.sum_res (by legal) (fun i => z.size_mod (z.size_mu (h i).1))]
  refine z.reach_rank lu h sep ⟨?_,a.trans hx.2⟩ hx a le_rfl
  have n i := (u i).mu_pos.le
  obtain ⟨v,rfl⟩ := lu.internal
  standardize with n
  let := Fintype.ofFinite I
  simpa using (Finset.sum_nonneg (s := Finset.univ) (fun i _ => n i))

omit lu h sep in
lemma split_bijective (hs : z.Lamp s) (ht : z.Lamp t) (apart : s.Apart t)
    (e : x = s.mu + t.mu) :
    ((z.ev s x).pair (z.ev t x)).Bijective := by
  refine Hom.Injective.bijective ?_ (le_of_eq ?_)
  · rw [Hom.injective_iff]
    intro p eq
    rw [Hom.pair_apply,El.ext_iff] at eq
    simp only [El.fst_pair,El.snd_pair,El.fst_zero,El.snd_zero] at eq
    let u (i : fixed Bool) : Slot := ★(if i then s else t)
    have either i : u i = s ∨ u i = t := by standardize; cases i <;> simp
    have sep (i j) (ne : i ≠ j) : (u i).Apart (u j) := by
      have pair := Or.symm apart
      standardize with ne apart pair
      cases i <;> cases j
      · exact (ne rfl).elim
      · exact pair
      · exact apart
      · exact (ne rfl).elim
    have sum : hsum (fun i => (u i).mu) = s.mu + t.mu := by
      standardize
      have h : ∀ f : Fintype Bool, @Finset.univ _ f = {true,false} := by
        intro f; ext i; cases i <;> simp
      rw [h]; simp
    apply z.reach_only (u := u) (by unfold u; legal)
      (fun i => (either i).elim (fun h => h.symm ▸ hs) (fun h => h.symm ▸ ht))
      sep hx (by rw [e,sum])
    intro i
    rcases either i with h|h
    · rw [h]; exact eq.1
    · rw [h]; exact eq.2
  · rw [HX.Obj.dim_prod,z.sheet_dim hs.mu,z.sheet_dim ht.mu,z.sheet_dim hx,e,
      Scale.res_add (z.size_mod (z.size_mu hs.1)) (z.size_mod (z.size_mu ht.1)),mul_add]
