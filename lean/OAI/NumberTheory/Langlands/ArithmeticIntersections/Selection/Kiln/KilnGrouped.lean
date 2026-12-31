module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.GroupedPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.GroupedBasic

/-! # Grouping survives selection -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln

open EN

variable {K L : LabelKit} {R : Arith} (M : Kiln L R) [M.Groups]
    (g : Grid K L) {A : Lab K} {v w : R.Place} {ι : Type} {f : ι → R.Place}

theorem mem_res (h : w.SectorOf v) {x}
    (hx : ((M.tile v).pool g).mem (A := A) x) :
    ((M.tile w).pool g).mem (fun t => M.ambient.res w (x t)) := by
  constructor
  · refine hx.1.mono fun d hd => ?_
    rw [← (M.ambient.restricts h).tens, ← (M.ambient.restricts h).push, hd]
  · obtain ⟨ι,f,hg,i,rfl⟩ := h
    exact (Groups.clean_iff hg _).mp hx.2 i

theorem mem_parts (h : v.Groups f) {x}
    (hx : ∀ i, ((M.tile (f i)).pool g).mem (A := A)
      (fun t => M.ambient.res (v := v) (f i) (x t))) :
    ((M.tile v).pool g).mem x := by
  constructor
  · have k := fun i => (hx i).1
    have := h.finite
    refine (Filter.eventually_all.mpr k).mono fun d hd => M.ambient.eq_of_parts h (fun i => ?_)
    have r := M.ambient.restricts (h.sector i)
    rw [r.push, r.tens, hd i]
  · exact (Groups.clean_iff h _).mpr fun i => (hx i).2

theorem rep_res (h : w.SectorOf v) (x : State ((M.sky g).loc v) A) (t) :
    ((M.tile w).pool g).rep ((M.sky g).res w x) t =
      M.res w (((M.tile v).pool g).rep x t) := by
  change ((M.tile w).pool g).rep (M.down g w x) t = _
  erw [down, dite_eq_left (M.mem_res g h (((M.tile v).pool g).mem_rep x)), Pool.rep_ofFamily]

private noncomputable abbrev N := M.ambient.pull (g.part 1)

private noncomputable def e (v) : ((M.sky g).loc v).Embed ((N M g).loc v) :=
  ((M.tile v).pool g).sub.embed

private theorem e_res (h : w.SectorOf v) (x : State ((M.sky g).loc v) A) :
    e M g w ((M.sky g).res w x) = (N M g).res w (e M g v x) := by
  have k := M.rep_res g h x 1
  erw [Pool.rep_one, Pool.rep_one] at k
  exact k

omit [M.Groups] in
private theorem reg_iff (x : State ((M.sky g).loc v) A) :
    (M.sky g).reg x ↔ (N M g).reg (e M g v x) := by
  have k := (M.tile v).tint.clean_rep x 1
  erw [Pool.rep_one] at k
  exact (and_iff_right k).symm

omit [M.Groups] in
private theorem dist_eval (ω : v.Eval) {x y : State ((M.sky g).loc v) A}
    (hx : (M.sky g).reg x) (hy : (M.sky g).reg y) :
    dist ((M.sky g).eval ω x) ((M.sky g).eval ω y) =
      dist ((N M g).eval ω (e M g v x)) ((N M g).eval ω (e M g v y)) :=
  ((M.tile v).pixels g).dist_eval ω hx hy

theorem restricts (h : w.SectorOf v) : (M.sky g).Restricts v w := by
  have r := (N M g).restricts h
  have hr {A} {x : State ((M.sky g).loc v) A} (hx : (M.sky g).reg x) :
      (M.sky g).reg ((M.sky g).res w x) := by
    rw [reg_iff, e_res M g h]; exact r.reg ((reg_iff M g x).mp hx)
  refine ⟨?_,?_,?_,?_,?_,@hr,?_⟩
  · intro A x
    rw [← (e M g w).inj, e_res M g h]
    exact r.sun x.1
  · intro A
    rw [← (e M g w).inj, e_res M g h]; exact r.zero A
  · intro A B d x
    rw [← (e M g w).inj, Geo.Embed.map_push, e_res M g h, e_res M g h,
      Geo.Embed.map_push, r.push]
  · intro A B x y
    rw [← (e M g w).inj, Geo.Embed.map_tens, e_res M g h, e_res M g h,
      e_res M g h, Geo.Embed.map_tens, r.tens]
  · intro A x t
    rw [← (e M g w).inj, e_res M g h]
    refine (r.warm (e M g v x) t).trans ?_
    rw [← e_res M g h]
    rfl
  · intro ω A x y hx hy
    rw [dist_eval M g _ (hr hx) (hr hy), dist_eval M g _ hx hy, e_res M g h, e_res M g h]
    exact r.eval ω ((reg_iff M g x).mp hx) ((reg_iff M g y).mp hy)

omit [M.Groups] in
theorem res_eq {x : State ((M.sky g).loc v) A} {y : State ((M.sky g).loc w) A}
    (h : ∀ t, M.ambient.res w (((M.tile v).pool g).rep x t) =
      ((M.tile w).pool g).rep y t) :
    (M.sky g).res w x = y := by
  change M.down g w x = y
  change ∀ t, M.res w _ = _ at h
  erw [down, funext h, dite_eq_left (((M.tile w).pool g).mem_rep y)]
  exact Subtype.ext (((M.tile w).pool g).rep_one y)

instance : (M.sky g).Grouped where
  restricts := M.restricts g
  res_self _ := M.res_eq g (fun _ => Sky.Grouped.res_self _)
  res_res hv hw _ x := by
    refine (M.res_eq g fun t => ?_).symm
    rw [M.rep_res g hw, M.rep_res g hv]
    exact (Sky.Grouped.res_res (N := M.ambient) hv hw _).symm
  dist_sq h _ x y := by
    rw [← (e M g _).dist_eq x y, Sky.Grouped.dist_sq h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e_res M g (h.sector i), ← e_res M g (h.sector i), Geo.Embed.dist_eq]
  exists_state {_ f v} h _ x := by
    choose z hz using fun t => Sky.Grouped.exists_state (N := M.ambient) h
      (fun i => ((M.tile (f i)).pool g).rep (x i) t)
    let P := (M.tile v).pool g
    have hm : P.mem z := by
      apply M.mem_parts g h
      intro i
      rw [funext (fun t => hz t i)]
      exact ((M.tile (f i)).pool g).mem_rep _
    refine ⟨P.ofFamily hm, fun i => ?_⟩
    erw [← (e M g _).inj, e_res M g (h.sector i)]
    have k := hz 1 i
    erw [Pool.rep_one] at k
    exact k
  reg_of_parts h _ x hx := by
    rw [reg_iff]
    refine Sky.Grouped.reg_of_parts h _ (fun i => ?_)
    rw [← e_res M g (h.sector i)]
    exact (reg_iff M g _).mp (hx i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln
