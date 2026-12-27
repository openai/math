module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Ink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shelf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MixedDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Pair

/-!
# Recovering support from expansions

For a supported frame, `via_expand` tests support of a static
propagator out of the local Laurent object by precomposing
with each expansion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol
open Filter Topology Read DSeq

variable {C : Context}

open XTide Laurent

variable (A : Sea C.R) (v : Place ℚ)

lemma ink_expand (fr : A.frame.Over (block C)) {a} (ha : A.wide.High a) :
    Ink C ((RCat.core _ _).obj (A.wide.E a)) (A.LA v)
      ((lit C.R.W).map (A.expand v ha)) :=
  .litMap (hem_of_tame C ((fr.tame (h := Place.sizeR)).coords.expand (.const ..) (.const ..) (fun _ => ha)))

variable {Z : L C.R} {g : (lit C.R.W).obj (A.LA v) ⟶ (lit C.R.W).obj Z}

private lemma tame_jetty {I : Type} {u : I → ℝ} {k l : I → ℤ}
    {j : ∀ i, Jetty v (k i) (l i)} (p : Jetty.Price Place.sizeR u j)
    (hi : ∀ i, A.wide.High (j i).base)
    {T : TameSys (Raw C.R.A)} [T.Law] [T.Packs (Raw.pack _)]
    (h : Frame.Tame T Place.sizeR (fun _ : Unit => 0) (fun _ => A.frame)) :
    DSeq.Tame T u fun i => (j i).launch A.frame (A.coords.band v) (𝟙 _) (hi i) := by
  have h : Frame.Tame T Place.sizeR u (fun _ => A.frame) :=
    (h.reindex (fun _ => ())).mono (.const ..)
  have b := h.coords.band (v := fun _ => v) (.const ..)
  exact p.launch h b (by simpa using (b.obj.here.B p.left p.right).id) hi

private lemma basis_lit (X : L C.R) (i j : X.ι) :
    (page C).map (Mat.id X.seq j i) = Read.basis ((lit C.R.W).obj X).seq i j := by
  by_cases e : j = i
  · subst j; rw [Mat.id_self,basis_self]; exact (page C).map_id _
  rw [Mat.id_ne e]
  exact ((page C).map_zero ..).trans
    (basis_ne (X := ((lit C.R.W).obj X).seq) e).symm

private lemma expansion_price {I : Type} {u : I → ℝ} {a} (p : SmallPole Place.sizeR u a)
    (hi : ∀ n, A.wide.High (a n)) :
    ColWt (weightSys _) u fun n i => ((lit C.R.W).map (A.expand v (hi n))) i () := by
  have ex := (((A.tame_coords.reindex (fun _ : I => ())).mono (.const u _)).expand
    (v := fun _ => v) (.const ..) p hi).entries
  have cost := C.R.W.preservesArchA.map_all ex
  let e := cost.reindex (fun z : Σ _ : I, (A.LA v).ι => ⟨z.1,(),z.2⟩)
  unfold ColWt
  refine e.mono ?_
  simp only [Entry.param,Entry.dx,Entry.dy]
  change Poly _ (fun z : Σ _ : I, (A.LA v).ι => |u z.1| + ell (0:ℤ) + _)
  simp only [Int.cast_zero,ell_zero,add_zero]
  exact .refl _

/-- Detect support at expansions. -/
lemma via_expand (fr : A.frame.Over (block C))
    (h : ∀ {a} (ha : A.wide.High a), Ink C ((RCat.core _ _).obj (A.wide.E a)) Z
      ((lit C.R.W).map (A.expand v ha) ≫ g)) : Ink C (A.LA v) Z g := by
  intro y x
  obtain ⟨w,hw⟩ := exists_ne v
  let d := (A.LA v).d x
  let j (n : ℕ) := Jetty.wide hw d (max (n : ℤ) d + 1) A.wide.ceil
  let u (n : ℕ) := ell n
  have p : Jetty.Price Place.sizeR u j := Jetty.price hw (.const ..) (by
    unfold u
    simp only [Int.cast_add,Int.cast_max,Int.cast_natCast, Int.cast_one]
    exact ((show Moderate _ (fun n : ℕ => (n : ℝ)) from Poly.refl _).max
      (.const ..)).add (.const ..)) (.const ..)
  have hi n : A.wide.High (j n).base := Jetty.wide_deg ..
  let f n := (lit C.R.W).map (A.expand v ((j n).high (hi n)))
  let m n := (j n).launch A.frame (A.coords.band v) (𝟙 _) (hi n)
  let b : Book ((lit C.R.W).obj (A.LA v)).seq :=
    ⟨ℕ, fun n => (page C).obj (A.wide.E (j n).pole), fun n i => f n i (),u⟩
  let r n := (page C).map (m n () x)
  have through (n : ℕ) : Through n (pre (r n) (b.col n))
      (Read.basis ((lit C.R.W).obj (A.LA v)).seq x) := by
    intro i hn
    have hx : (A.LA v).mid d (max (n : ℤ) d + 1) x :=
      ⟨le_rfl,(le_max_right _ _).trans_lt (lt_add_one _)⟩
    have e := (j n).launch_ball A.frame (hi n) (A.coords.band v) (𝟙 _)
      (A.coords.expand v ((j n).high (hi n))) (A.coords.expand_allows v _ (j n).start.le)
      (by rw [Category.comp_id]; exact A.coords.expand_proj v _ _ _) x hx i
      (hn.trans ((le_max_left _ _).trans_lt (lt_add_one _)))
    rw [comp_core_apply] at e
    refine ((page C).map_comp _ _).symm.trans <| (congrArg ((page C).map) e).trans ?_
    exact basis_lit (A.LA v) x i
  have price : ColWt (weightSys _) u (fun n => pre (r n) (b.col n)) := by
    refine ColWt.pre ?_ (C.R.W.preservesArchA.map_all
      ((tame_jetty A v p hi A.tame).get (fun _ => ()) (fun _ => x)
        (.const _ (0:ℤ)) (.const ..)))
    exact expansion_price A v p.pole _
  obtain ⟨_,hg⟩ := g.pbound
  have read : Reads b (g.mat y) (fun n => (f n ≫ g) y ()) := fun n => (f n).hasSum g y ()
  refine Dot.closed.mem_of_tendsto ((hg.pdecays y).approx read through
    (price.reindex Prod.snd (.refl _))) (.of_forall fun n => ?_)
  exact Dot.comp (.lit ((tame_jetty A v p hi fr.tame).entries ⟨n,x,()⟩))
    (h _ y ())

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
