module
public import OAI.NumberTheory.EllipticRank.Flux.Split
public import OAI.NumberTheory.EllipticRank.HX.Tail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open IPred

/-- One-coordinate splitting inequalities for the score,
  telescoped over coordinates. -/
theorem Score.fragment_bound {v : Form p} (h : Score v) (a : p.Seat)
    (U : (a.pow I).X.Sub) :
    v (a.pow I) U ≤ Scale.sum fun i => v a (U.fragment i) := by
  have hv : Legal v := h.legal
  have e := sum_before fun q : IPred I => v (a.pow I) (U.tail q)
  rw [U.tail_emptyP, U.tail_fullP,h.bot, sub_zero] at e
  rw [← e]
  refine Scale.sum_mono (by legal) (by legal) fun i => ?_
  rw [U.tail_plus, sub_le_iff_le_add']
  exact h.split (.eval a i) _

abbrev row (a : I → p.Seat) := Πₕ i, (a i).X

/-- A packing splits with compatible projections. -/
structure Packing (a : I → p.Seat) (b : p.Seat) (f : row a ⟶ₕ b.X) : Prop where
  legal : Legal a
  single (i) : Moves (a i) b (f.comp (Hom.single (fun i => (a i).X) i))
  eval (i) : ∃ r, Moves b (a i) r ∧ r.comp f = Hom.eval (fun i => (a i).X) i

variable {a : I → p.Seat} {b : p.Seat} {f : row a ⟶ₕ b.X}

theorem Packing.pow (c : p.Seat) :
    Packing (fun _ => c) (c.pow I) (Hom.id _) where
  legal := by legal
  single i := by simpa using Moves.single c i
  eval i := ⟨_,Moves.eval c i,by simp⟩

/-- Score additivity for packing. Here one-coordinate splits are exact
  due to product structure and `split_eq`. -/
theorem Score.pack {v : Form p} (h : Score v) (k : Packing a b f)
    (U : ∀ i, (a i).X.Sub) (hU : Legal U := by legal) :
    v b (f.image (.pi U)) = Scale.sum fun i => v (a i) (U i) := by
  have ha : Legal a := k.legal
  let T := HX.Obj.Sub.pi U
  have hv : Legal v := h.legal
  have e := sum_before fun q : IPred I => v b (f.image (T.tail q))
  rw [T.tail_emptyP,T.tail_fullP,Hom.image_bot,h.bot,sub_zero] at e
  refine e.symm.trans (congrArg Scale.sum (funext fun i => ?_))
  obtain ⟨r,hr,w⟩ := k.eval i
  have x : r.image (f.image (T.tail (before i))) = U i := by
    rw [←Hom.image_comp,w]
    exact HX.Obj.Sub.fragment_pi U i
  have s := h.split_eq hr (k.single i)
    (by rw [←Hom.comp_assoc,w]; ext; simp (disch := licit))
    (f.image (T.tail (before i))) (by
      rw [x,Hom.image_comp]
      exact f.image_mono (HX.Obj.Sub.inject_tail_pi U i))
  rw [x, ← Hom.image_inf_preimage,Hom.ker,← Hom.preimage_comp,w] at s
  rw [T.tail_plus,sub_eq_iff_eq_add']
  exact s

theorem Score.pi {v : Form p} (h : Score v) (c : p.Seat)
    (U : I → c.X.Sub) (hU : Legal U := by legal) :
    v (c.pow I) (.pi U) = Scale.sum fun i => v c (U i) := by
  simpa only [Hom.id_image] using h.pack (Packing.pow c) U

theorem Score.pow {v : Form p} (h : Score v) (c : p.Seat)
    (U : c.X.Sub) (T : NSA.Obj.{0}) [z.G.Small T] :
    v (c.pow T) (U.pow T) = z.G.res (hcard T) * v c U := by
  rw [HX.Obj.Sub.pow,h.pi c (fun _ => U),Scale.sum_const]

theorem Packing.injective (k : Packing a b f) : f.Injective := by
  have ha : Legal a := k.legal
  rw [Hom.injective_iff]
  intro x hx
  ext i
  obtain ⟨r, _, e⟩ := k.eval i
  simpa (disch := licit) [hx] using
    congrArg (fun g : _ ⟶ₕ _ => g x) e.symm

theorem Packing.comp {c : p.Seat} {g : b.X ⟶ₕ c.X} {r : c.X ⟶ₕ b.X}
    (k : Packing a b f) (hg : Moves b c g) (hr : Moves c b r)
    (e : r.comp g = Hom.id _) : Packing a c (g.comp f) where
  legal := k.legal
  single i := by rw [Hom.comp_assoc]; exact hg.comp (k.single i)
  eval i := by
    obtain ⟨s,hs,w⟩ := k.eval i
    exact ⟨_,hs.comp hr,by rw [Hom.comp_assoc, ← Hom.comp_assoc r, e]; simpa using w⟩
