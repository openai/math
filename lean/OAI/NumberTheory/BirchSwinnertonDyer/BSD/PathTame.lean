module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.PathCharge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RChain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

universe v u₀

namespace BSD.Depth


/-!
## Products of arithmetic depth matrices

The tame series argument parallels `DWt`. For H/G we must pay
the possible additional costs of depth; the negative and positive
parts are bounded separately. We use a terminal label worsened so
that its penalty is at most 1; then the grading already absorbs the
additional costs, via the polynomial excursion lemma (`RChain`).
We need not change the terminal label for the actual rank estimate.
-/

open RankCat

variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law] {r : Regime}
    {I : Type} {u : I → ℝ} {n : I → ℕ}
    {X : ∀ i, Fin (n i+1) → DSeq C}
    {x : ∀ i, (X i fstV).ι} {y : ∀ i, (X i lastV).ι}
    {l : ∀ i, Fin (n i) → Label} {m : I → Label}
    {F : ∀ i k, Mat (X i (src k)) (X i (tgt k))}

private theorem slack_label {x y : I → ℝ}
    (hn : Poly u (fun i => n i))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    (hx : Moderate u x) (hy : Moderate u y) :
    ∃ m, Regular u m ∧ (∀ i, Label.ChainBound (l i) (m i)) ∧
      ∀ i, -(m i).phi (x i) (y i) ≤ 1 := by
  let b i := Label.single 0 (1 + |x i - y i|) (by positivity)
  have hb : Regular u b := ⟨.const .., .const .., hx.sub hy⟩
  refine ⟨_,(Regular.chain hn hl).sup hb,fun i => ?_,fun i => ?_⟩
  · have h := Label.chainBound_chain (l i)
    exact ⟨(min_le_left ..).trans h.lo, h.hi.trans (le_max_left ..),
      fun k => (h.budget k).trans (le_max_left ..)⟩
  · refine (neg_le_neg (Label.phi_mono le_sup_right _ _)).trans ?_
    rw [Label.phi_iff]
    simp [b]
    linarith [le_abs_self (x i - y i)]

omit [RankCat C] in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.GoodMap.chain
    {X : ∀ i, Fin (n i+1) → C} {f : ∀ i k, X i (src k) ⟶ X i (tgt k)}
    (hn : Poly u (fun i => n i))
    (hx : T.GoodObj u (fun i => X i fstV))
    (hf : T.GoodMap (fun p : Σ i, Fin (n i) => u p.1) (fun p => f p.1 p.2)) :
    T.GoodMap u (fun i => BSD.chain (f i)) := by
  apply TameSys.GoodMap.glue (fun i => n i = 0)
  · have aux {n : ℕ} (h : n = 0) {X : Fin (n+1) → C}
        (f : ∀ k, X (src k) ⟶ X (tgt k)) :
        ∃ e, eqToHom e = BSD.chain f := by subst n; exact ⟨rfl,rfl⟩
    choose e he using fun i : {i // n i = 0} => aux i.property (f i.val)
    exact ((hx.reindex Subtype.val).eqToHom e).congr he
  · exact TameSys.GoodMap.chain_pos (X := fun i : {i // ¬ n i = 0} => X i.val)
      (hn.comp Subtype.val) (fun i => Nat.pos_of_ne_zero i.property)
      (hf.reindex (fun p : Σ i : {i // ¬ n i = 0}, Fin (n i.val) => ⟨p.1.val,p.2⟩))

omit [Preadditive C] [RankCat C] [T.Law] in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.GoodMap.transport {A B A' B' : I → C} {f : ∀ i, A i ⟶ B i}
    (h : T.GoodMap u f)
    (ha : ∀ i, A i = A' i) (hb : ∀ i, B i = B' i) :
    T.GoodMap u (fun i => cast (congrArg₂ Quiver.Hom (ha i) (hb i)) (f i)) := by
  obtain rfl := funext ha
  obtain rfl := funext hb
  exact h

omit [RankCat C] in
theorem RTame.vertices
    (hx : RTame T u (fun i => X i fstV))
    (hy : RTame T (fun p : Σ i, Fin (n i) => u p.1) (fun p => X p.1 (tgt p.2))) :
    RTame T (fun p : Σ i, Fin (n i+1) => u p.1) (fun p => X p.1 p.2) := by
  apply RTame.glue (fun p => p.2 = fstV)
  · rw [funext (fun p : {p : Σ i, Fin (n i+1) // p.2 = fstV} => congrArg (X p.val.1) p.property)]
    exact hx.reindex _
  · have hv {n} (j : Fin (n+1)) : j ≠ fstV → ∃ k, j = tgt k := by
      cases j using casesV
      · simp
      · exact fun _ => ⟨_,rfl⟩
    choose k he using fun p : {p : Σ i, Fin (n i+1) // ¬p.2 = fstV} => hv _ p.property
    rw [funext (fun p => congrArg (X p.val.1) (he p))]
    exact hy.reindex (fun p => ⟨_,k p⟩)

namespace RWt

theorem path_grade
    (hn : Poly u (fun i => n i))
    (hX : RTame T u (fun i => X i fstV))
    (h : RWt T r (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => F p.1 p.2))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    (hc : r ≠ .L → RChain u l)
    (hx : Moderate u (fun i => (X i fstV).d (x i)))
    (hy : Moderate u (fun i => (X i lastV).d (y i)))
    (hp : r.Pay u (fun i => (X i fstV).d (x i)) (fun i => (X i lastV).d (y i)))
    (hm : Regular u m)
    (hw : ∀ i, -(m i).phi ((X i fstV).d (x i)) ((X i lastV).d (y i)) ≤ 1) :
    T.GoodMap
      (fun q : Σ i, MPath (X i) (x i) (y i) =>
        |u q.1| + q.2.slackGrade (l q.1) (m q.1))
      (fun q => Mat.pathTerm (F q.1) q.2) := by
  let J := Σ i, MPath (X i) (x i) (y i)
  let d (q : J) := q.2.slackGrade (l q.1) (m q.1)
  let b (q : J) := |u q.1| + d q
  have hb : Poly b (MPath.slackParam u l m) :=
    (Poly.refl _).of_le' fun q => by
      change |(|u q.1|) + ell (d q)| ≤ _
      rw [abs_of_nonneg (by positivity)]
      exact add_le_add le_rfl ((ell_le _).trans (Nat.abs_cast _).le)
  have hd : Poly b (fun q => d q) :=
    (Poly.refl _).of_le' fun q => by
      rw [Nat.abs_cast]; exact le_add_of_nonneg_left (abs_nonneg _)
  have h0 : Poly b (fun q => u q.1) := MPath.slackPoly.mono hb
  have hn' := (hn.comp Sigma.fst).mono h0
  have h1 := (MPath.moderate_depth hn hl hm hx hy).mono (hb.comp Sigma.fst)
  have h2 : r.Pay b (fun q => q.2.depth fstV) (fun q => q.2.depth lastV) := by
    simp only [MPath.depth, MPath.first, MPath.last]
    exact (hp.reindex Sigma.fst).mono h0
  have h3 := h2.edges (z := fun q => q.2.depth) hn'
    (fun hr => ((hc hr).reindex Sigma.fst).mono h0)
    (((Poly.const _ 2).mul (hd.add (.const _ 1))).add (.const _ 1))
    (fun q => by positivity)
    (fun q k => (q.2.single_bound (l q.1) (m q.1) k).trans (by
      rw [sub_eq_add_neg]; exact add_le_add le_rfl (hw q.1)))
  unfold Mat.pathTerm
  refine TameSys.GoodMap.transport ?_
    (fun q => congrArg _ q.2.first) (fun q => congrArg _ q.2.last)
  refine TameSys.GoodMap.chain
    (X := fun q : J => fun i => (X q.1 i).obj (q.2 i)) hn' ?_ ?_
  · simp only [MPath.first]
    exact ((hX.get x hx).reindex Sigma.fst).mono h0
  · refine (h.entries.reindex (fun z : Σ q : J, Fin (n q.1) =>
      ⟨⟨z.1.1,z.2⟩, z.1.2 (src z.2), z.1.2 (tgt z.2)⟩)).mono ?_
    exact h3.param (((h0.abs.comp Sigma.fst).add
      (h1.comp (fun z : Σ q : J, Fin (n q.1) => ⟨z.1,src z.2⟩)).ell).add
      (h1.comp (fun z : Σ q : J, Fin (n q.1) => ⟨z.1,tgt z.2⟩)).ell)

variable [T.RankComplete]

theorem subpath_series
    (hn : Poly u (fun i => n i))
    (hX : RTame T u (fun i => X i fstV))
    (h : RWt T r (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => F p.1 p.2))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    (hc : r ≠ .L → RChain u l)
    (hx : Moderate u (fun i => (X i fstV).d (x i)))
    (hy : Moderate u (fun i => (X i lastV).d (y i)))
    (hp : r.Pay u (fun i => (X i fstV).d (x i)) (fun i => (X i lastV).d (y i)))
    (s : ∀ i, Set (MPath (X i) (x i) (y i))) :
    T.GoodMap u (fun i => ∑' p : s i, Mat.pathTerm (F i) p.val) ∧
      ∀ i, Summable (fun p : s i => Mat.pathTerm (F i) p.val) ∧
        Summable (fun p : s i => rk (Mat.pathTerm (F i) p.val)) := by
  obtain ⟨m,hm,hb,hw⟩ := slack_label hn hl hx hy
  have hV := RTame.vertices (X := X) hX h.target
  have hY := hV.reindex (fun i => ⟨i,lastV⟩)
  let g := (MPath.slackGrading hn hl hm hx hy hV.format).subtype (fun i p => p ∈ s i)
  let e (q : Σ i, s i) : Σ i, MPath (X i) (x i) (y i) := ⟨q.1,q.2.val⟩
  refine TameSys.RankComplete.series g (hX.get x hx) (hY.get y hy)
    ((path_grade (X := X) hn hX h hl hc hx hy hp hm hw).reindex e) ?_
  have hg := MCharge.path_grade (X := X) (w := fun _ _ => 0)
    hn h.mcharge hl hm hb hx hy
  refine Stretched.unpad ((charged_iff_stretched.mp (hg.reindex e)).lower ?_)
  intro q
  simp only [Finset.sum_const_zero, zero_add]
  change (g.deg q.1 q.2 : ℝ) ≤ -(_ - 2 * g.deg q.1 q.2)
  rw [neg_sub]
  exact le_trans (by linarith [show (0 : ℝ) ≤ g.deg q.1 q.2 by positivity])
    ((le_sub_self_iff _).2 (Label.phi_nonpos ..))

/-- Rank and tameness estimates for arbitrary path subsets. -/
theorem subpaths_bound
    (hn : Poly u (fun i => n i))
    (hX : RTame T u (fun i => X i fstV))
    (h : RWt T r (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => F p.1 p.2))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    (hc : r ≠ .L → RChain u l)
    (hm : Regular u m)
    (hb : ∀ i, Label.ChainBound (l i) (m i))
    (s : ∀ i y x, Set (MPath (X i) x y)) :
    RWt T r u m (fun i => Mat.of fun y x => ∑' p : s i y x, Mat.pathTerm (F i) p.val) := by
  have hV := RTame.vertices (X := X) hX h.target
  refine ⟨hX,hV.reindex (fun i => ⟨i,lastV⟩),?_,?_⟩
  · let J := MEntry (fun i => X i fstV) (fun i => X i lastV)
    have hp : Poly (Entry.rparam u r : J → ℝ) (Entry.param u) := Entry.poly_rparam_param u r
    have hu := (Entry.poly u).mono hp
    exact (subpath_series (X := fun e : J => X e.i) (l := fun e => l e.i) (F := fun e => F e.i)
      ((hn.comp Entry.i).mono hu)
      ((hX.reindex Entry.i).mono hu)
      ((h.reindex (fun p : Σ e : J, Fin (n e.i) => ⟨p.1.i,p.2⟩)).mono (hu.comp Sigma.fst))
      ((hl.reindex (fun p : Σ e : J, Fin (n e.i) => ⟨p.1.i,p.2⟩)).mono (hu.comp Sigma.fst))
      (fun hr => ((hc hr).reindex Entry.i).mono hu)
      (x := Entry.x) (y := Entry.y)
      ((Entry.moderate_x u).mono hp) ((Entry.moderate_y u).mono hp) (Entry.pay u r)
      (fun e => s e.i e.y e.x)).1
  · simpa only [Finset.sum_const_zero, mCharge_zero_iff] using
      MCharge.subpaths_bound (X := X) (w := fun _ _ => 0) hn hV.format h.mcharge hl hm hb s

end RWt

variable [T.RankComplete]

section
variable {n : ℕ} {X : Fin (n+1) → DSeq C} {F : ∀ k, Mat (X (src k)) (X (tgt k))}

theorem IsRMap.summable_subpaths
    (h : ∀ k, IsRMap T r (F k))
    (hX : RSeq T (X fstV))
    (y x) (s : Set (MPath X x y)) :
    Summable (fun p : s => Mat.pathTerm F p.val) ∧
      Summable (fun p : s => rk (Mat.pathTerm F p.val)) := by
  choose l hl using h
  exact (RWt.subpath_series (X := fun _ : Unit => X) (l := fun _ => l)
    (F := fun _ => F) (x := fun _ => x) (y := fun _ => y)
    (.const ..) hX (RWt.of_slices (fun k => hl k))
    (Regular.glue_slices (fun _ => by dsimp only; exact .const ..))
    (fun _ => ⟨poly_glue_slices (fun _ => by dsimp only; exact .const ..),
      poly_glue_slices (fun _ => by dsimp only; exact .const ..),
      poly_glue_slices (fun _ => by dsimp only; exact .const ..)⟩)
    (.const ..) (.const ..) ⟨fun _ => .const ..,fun _ => .const ..⟩ (fun _ => s)).2 ()
theorem IsRMap.summable_paths
    (h : ∀ k, IsRMap T r (F k))
    (hX : RSeq T (X fstV))
    (y x) :
    Summable (fun p : MPath X x y => Mat.pathTerm F p) ∧
      Summable (fun p : MPath X x y => rk (Mat.pathTerm F p)) :=
  (summable_subpaths h hX y x Set.univ).imp
    (Equiv.Set.univ _).summable_iff.mp (Equiv.Set.univ _).summable_iff.mp

theorem IsRMap.pathsOK
    (h : ∀ k, IsRMap T r (F k)) : Mat.PathsOK F := by
  induction n with
  | zero => exact Mat.PathsOK.nil F
  | succ n ih =>
    obtain ⟨_,h₀⟩ := h fstV
    exact Mat.PathsOK.cons
      (fun y x => (IsRMap.summable_paths h h₀.source y x).1)
      (ih (fun i => h (tgt i)))

end

namespace RWt

theorem chain_bound
    (hn : Poly u (fun i => n i))
    (hX : RTame T u (fun i => X i fstV))
    (h : RWt T r (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => F p.1 p.2))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    (hc : r ≠ .L → RChain u l)
    (hm : Regular u m)
    (hb : ∀ i, Label.ChainBound (l i) (m i)) :
    RWt T r u m (fun i => Mat.chain (F i)) := by
  refine (subpaths_bound (X := X) hn hX h hl hc hm hb (fun _ _ _ => Set.univ)).congr fun i => ?_
  ext y x
  exact ((Equiv.Set.univ _).hasSum_iff.mpr
    (IsRMap.pathsOK (F := F i) (fun k => (h.bound ⟨i,k⟩).isRMap) y x)).tsum_eq

/-- Joint estimate for products. For L, omit `hc` using `chain_L`. -/
theorem chain
    (hn : Poly u (fun i => n i))
    (hX : RTame T u (fun i => X i fstV))
    (h : RWt T r (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => F p.1 p.2))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    (hc : RChain u l) :
    RWt T r u (fun i => Label.chain (l i)) (fun i => Mat.chain (F i)) :=
  chain_bound (X := X) hn hX h hl (fun _ => hc) (Regular.chain hn hl)
    (fun _ => Label.chainBound_chain _)

/-- For L, only logarithmic control required on slopes and budgets. -/
theorem chain_L
    (hn : Poly u (fun i => n i))
    (hX : RTame T u (fun i => X i fstV))
    (h : RWt T .L (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => F p.1 p.2))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)) :
    RWt T .L u (fun i => Label.chain (l i)) (fun i => Mat.chain (F i)) :=
  chain_bound (X := X) hn hX h hl (fun g => (g rfl).elim) (Regular.chain hn hl)
    (fun _ => Label.chainBound_chain _)

end RWt
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
