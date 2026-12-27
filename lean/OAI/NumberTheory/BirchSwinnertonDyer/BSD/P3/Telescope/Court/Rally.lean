module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Court.Pilot

/-!
# The hop recursion

Compute the restriction from the singleton to a pair, using a
chain of hops, starting in a compact range. The two branches of
one hop combine to a single delayed step.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Court

open Stars SharedCat CategoryTheory Preadditive Real

variable {C : Type*} [Category* C] {ι : Type} {K : Court ι} {X : K.Star ⥤ C}

lemma factor {A S B Z : K.Star}
    (f : S ⟶ A) (g : X.obj A ⟶ X.obj S) (e : g ≫ X.map f = 𝟙 _)
    (l : S ⟶ B) (r : B ⟶ Z) (u : A ⟶ Z) :
    g ≫ X.map l ≫ X.map r = X.map u := by
  rw [← X.map_comp, show l ≫ r = f ≫ u from rfl, X.map_comp, ← Category.assoc, e, Category.id_comp]

variable [Preadditive C] [FDel C] [LinearOrder ι]
variable {m : Meter C} {D : m.Drive} {p : K.Plan} {n : ℕ}
variable {I : Type} {d : I → ℝ}

namespace Ready
variable (h : K.Ready D X n) (b : ∀ i, Beat p (d i)) (T : Triangle K)
include h

/-- Pay for the bottom arrow, reserving half a unit of delay per hop. -/
lemma bottom (r : Bool) :
    D.Quick d (1/2) (fun i => X.map (homOfLE ((b i).bottom T r))) := by
  have hd i := (b i).hd
  let f (i) : single T.h ⟶ T.prev.node (p.pair (b i).s) :=
    homOfLE (single_le ((T.prev.node _).val.root_mem))
  obtain ⟨g,qg,eg⟩ := h.fat p hd le_rfl
    (fun i => T.prev.ctrl (p.pair_ctrl (hd i) (b i).hs)) (fun _ => T.prev.light _)
    (fun _ => rfl) f
  have up := D.const d (h.timed (T.side.lift (p.aux r))
    (fun z hz => le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (T.side.aux_delay r z hz)))
  have last := h.still.stay hd
    (fun i => T.side.ctrl ((p.aux_ctrl (hd i) r).mono (by linarith) (by linarith)))
    (fun i => (b i).triple_ctrl T r) (fun _ => rfl)
    (fun i => homOfLE ((b i).outer T r))
  exact (D.comp_left qg (D.comp_right up last)).congr (fun i => factor _ _ (eg i) _ _ _)

omit h [Preadditive C] [FDel C] [LinearOrder ι] in
private lemma square {S A B U Z : K.Star}
    (l : S ⟶ A) (a : A ⟶ Z) (t : S ⟶ B) (k : B ⟶ U) (v : U ⟶ Z)
    (r : X.obj Z ⟶ X.obj U) (e : X.map v ≫ r = 𝟙 _) :
    X.map l ≫ X.map a ≫ r = X.map t ≫ X.map k := by
  rw [← Category.assoc, ← X.map_comp, show l ≫ a = (t ≫ k) ≫ v from rfl,
    X.map_comp, Category.assoc,e,Category.comp_id,X.map_comp]

lemma child (r) :
    ∃ F : ∀ i, X.obj (T.prev.node (p.pair (b i).s)) ⟶ X.obj ((b i).kid T r),
      D.Quick d (1/2) F ∧
      ∀ i, X.map (T.prev.lift _) ≫ F i = X.map (T.L.lift _) ≫ X.map ((b i).toKid T r) := by
  obtain ⟨R,q,-⟩ := h.still.remove (fun i => (b i).hd) (fun i => (b i).wire T r)
    (fun i => (b i).paid T r)
  refine ⟨_, D.comp_right (h.bottom b T r) (q _ _ _ (Beat.pin T)), fun i => ?_⟩
  exact square _ _ _ _ ((b i).insert T r) _ ((R i).retract (Beat.pin T))

omit h [FDel C] [LinearOrder ι] in
private lemma combine {S A B L R : C} (a : S ⟶ A) (z : S ⟶ B)
    (l : B ⟶ L) (r : B ⟶ R) (j : L ⟶ B) (k : R ⟶ B)
    (e : l ≫ j + r ≫ k = 𝟙 _)
    (F : A ⟶ L) (G : A ⟶ R) (f : a ≫ F = z ≫ l) (g : a ≫ G = z ≫ r) :
    a ≫ (F ≫ j + G ≫ k) = z := by
  rw [comp_add, ← Category.assoc, f, ← Category.assoc a, g, Category.assoc, Category.assoc,
    ← comp_add, e, Category.comp_id]

/-- One beat. -/
lemma beat :
    ∃ F : ∀ i, X.obj (T.prev.node (p.pair (b i).s)) ⟶ X.obj (T.L.node (p.pair (b i).t)),
      D.Quick d (1/2) F ∧
      ∀ i, X.map (T.prev.lift _) ≫ F i = X.map (T.L.lift _) := by
  obtain ⟨F,qf,f⟩ := h.child b T false
  obtain ⟨G,qg,g⟩ := h.child b T true
  obtain ⟨j,k,qj,qk,e⟩ := h.still.join (fun i => (b i).hd) (fun i => (b i).cut T)
  exact ⟨_, D.add (D.comp_right qf qj) (D.comp_right qg qk),
    fun i => combine _ _ _ _ _ _ (e i) _ _ (f i) (g i)⟩

variable (p) (L : Leg K)

lemma double (hd : ∀ i, 0 ≤ d i) (s t : I → ℝ) (hs : ∀ i, p.B ≤ s i)
    (ht : ∀ i, t i ≤ d i + p.H) (e : ∀ i, t i = s i + 3) :
    ∃ F : ∀ i, X.obj (L.node (p.pair (s i))) ⟶ X.obj (L.node (p.pair (t i))),
      D.Quick d 1 F ∧
      ∀ i, X.map (L.lift _) ≫ F i = X.map (L.lift _) := by
  obtain ⟨T,rfl⟩ := Triangle.exists_triangle L
  let a i : Beat p (d i) :=
    ⟨hd i,s i,s i+3/2,rfl,hs i,by linarith [e i, ht i]⟩
  let z i : Beat p (d i) :=
    ⟨hd i,s i+3/2,t i,by linarith [e i],by linarith [hs i], ht i⟩
  obtain ⟨F,qf,f⟩ := h.beat a T.swap
  obtain ⟨G,qg,g⟩ := h.beat z T
  rw [show (1:ℝ)=1/2+1/2 by norm_num]
  refine ⟨_, D.comp qf qg, fun i => ?_⟩
  change X.map (T.swap.prev.lift (p.pair (a i).s)) ≫ F i ≫ G i = _
  rw [← Category.assoc,f i]
  exact g i

variable [m.Lawful]

lemma bounded (hd : ∀ i, 0 ≤ d i) {t : I → ℝ} (ht : ∀ i, t i ∈ p.ball (d i))
    (hb : ∀ i, t i ≤ p.B+3) :
    m.Good d (fun i => X.map (L.lift (p.pair (t i)))) := by
  obtain ⟨s,hs,fin,cov⟩ := (isCompact_Icc (a := -p.H) (b := p.B+3)).finite_cover_balls p.pos
  have ex i : ∃ z ∈ s, |t i-z| < p.u := by
    obtain ⟨z,m,h⟩ := Set.mem_iUnion₂.mp (cov (show t i ∈ _ from ⟨(ht i).1,hb i⟩))
    exact ⟨z,m,by simpa [Metric.mem_ball,Real.dist_eq] using h⟩
  choose z hz close using ex
  apply Meter.Good.finite fin.toFinset z (fun i => fin.mem_toFinset.mpr (hz i))
  intro a ha J g hg
  let f (j : J) : L.node (p.hangar a) ⟶ L.node (p.pair (t (g j))) :=
    homOfLE (L.le (L.leaf _).1 rfl (p.hangar_contains ((hg j) ▸ (close (g j)).le)))
  exact ((Meter.Good.const _ (X.map (L.lift (p.hangar a)))).comp (h.slow.stay (fun j => hd (g j))
    (fun j => L.ctrl (p.hangar_ctrl (hd _) (hs (fin.mem_toFinset.mp ha))))
    (fun j => L.ctrl (p.pair_ctrl (hd _) (ht (g j)))) (fun _ => rfl) f)).congr
      (fun _ => (X.map_comp _ _).symm)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound in
/-- Good estimates on single to pair over all the recursive range. -/
lemma pair (hd : ∀ i, 0 ≤ d i) (t : I → ℝ) (ht : ∀ i, t i ∈ p.ball (d i)) :
    m.Good d (fun i => X.map (L.lift (p.pair (t i)))) := by
  let k i := ⌊(t i-p.B)/3⌋₊
  have bot (i) (h : 0 < k i) : p.B ≤ t i - 3*k i := by
    have : (k i : ℝ) ≤ _ := Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp h))
    linarith
  have size : Poly d (fun i => k i) := by
    refine ((Poly.refl d).add (.const _ p.H)).of_le' (fun i => ?_)
    rw [Nat.abs_cast]
    rcases Nat.eq_zero_or_pos (k i) with e|s
    · rw [e,Nat.cast_zero]
      linarith [hd i,p.large]
    linarith [bot i s,p.inside,(ht i).2]
  let x i (j : Fin (k i+1)) := t i - 3*k i + 3*j.val
  have init i : x i fstV = t i - 3*k i := by simp [x,fstV]
  have last : (fun i => x i lastV) = t := by funext i; simp [x,lastV]
  have top i j : x i j ≤ d i + p.H := by
    have : (j.val : ℝ) ≤ k i := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    unfold x
    linarith [(ht i).2]
  rw [← last]
  refine D.through (fun i j => X.map (L.lift (p.pair (x i j)))) size
    (h.bounded p L hd (fun i => ⟨?_,top i fstV⟩) ?_) ?_
  · rw [init]
    rcases Nat.eq_zero_or_pos (k i) with e|s
    · simpa [e] using (ht i).1
    linarith [bot i s,p.inside,p.large]
  · intro i
    rw [init]
    have : (t i-p.B)/3 < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨F,q,e⟩ := h.double p L (fun ij : Σ i, Fin (k i) => hd ij.1)
    (fun ij => x ij.1 (src ij.2)) (fun ij => x ij.1 (tgt ij.2))
    (fun ij => (bot _ (Fin.pos ij.2)).trans (le_add_of_nonneg_right (by positivity)))
    (fun _ => top _ _) (by intro ij; simp [x,src,tgt]; ring)
  exact ⟨F,q,fun i j => e ⟨i,j⟩⟩

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Court
