module

public import OAI.Geometry.PlaneColoring.Grid.TilesGrid

/-!
# Marked cut lemma

We use a two-dimensional grid cut argument twice, both for protecting the seed and
for partitioning light loci. A finite connected vertex set has all its cut edges marked.
In a triangle with two cut edges the marks agree. We show that some *one* mark encloses
the entire vertex set. No Jordan curve theorem needed: the part of the indicator
gradient supported by edges of one mark is still a closed cochain.
-/

public section
namespace OAI.Geometry.PlaneColoring.Grid
open Set

private theorem line_integrate (f : ℤ → ℤ) (b : ℤ) :
    ∃ p : ℤ → ℤ, p b = 0 ∧ ∀ z, p (z+1) - p z = f z := by
  let p (z : ℤ) : ℤ := Int.inductionOn' (motive := fun _ => ℤ) z b 0
    (fun k _ n => n + f k) (fun k _ n => n - f (k-1))
  refine ⟨p, Int.inductionOn'_self, fun z => ?_⟩
  by_cases hz : b ≤ z
  · dsimp only [p]
    rw [Int.inductionOn'_add_one hz]
    omega
  · have : p (z+1-1) = p (z+1) - f (z+1-1) :=
      Int.inductionOn'_sub_one (by omega : z+1 ≤ b)
    rw [add_sub_cancel_right] at this
    omega

private theorem line_constant (f : ℤ → ℤ) (hf : ∀ z, f (z+1) = f z) (b z : ℤ) :
    f z = f b := by
  induction z using Int.inductionOn' (b := b) with
  | zero => rfl
  | succ z _ h => rw [hf, h]
  | pred z _ h => rw [← hf, sub_add_cancel, h]

/-- Integrate a grid cochain, using as zero column the line `x=b` along which
the increments vanish. -/
private theorem integrate (a : V → V → ℤ) (b : ℤ)
    (ha : ∀ u v, a u v = -a v u)
    (h₀ : ∀ y, a (b,y) (b,y+1) = 0)
    (hc : ∀ f : Face, a (f.vert 0) (f.vert 1) + a (f.vert 1) (f.vert 2) +
      a (f.vert 2) (f.vert 0) = 0) :
    ∃ p : V → ℤ, (∀ y, p (b,y) = 0) ∧
      ∀ ⦃u v⦄, Adj u v → p v - p u = a u v := by
  choose g zero hor using fun y => line_integrate (fun x => a (x,y) (x+1,y)) b
  have lo (x y) : a (x,y) (x+1,y) + a (x+1,y) (x+1,y+1) + a (x+1,y+1) (x,y) = 0 := by
    simpa [Face.vert, offset] using hc ⟨(x,y),false⟩
  have ver (x y) : g (y+1) x - g y x = a (x,y) (x,y+1) := by
    have h := line_constant (fun x => g (y+1) x - g y x - a (x,y) (x,y+1)) ?_ b x
    · rw [zero (y+1), zero y, h₀] at h
      omega
    intro z
    have up : a (z+1,y+1) (z,y+1) + a (z,y+1) (z,y) + a (z,y) (z+1,y+1) = 0 := by
      simpa [Face.vert, offset] using hc ⟨(z,y),true⟩
    rw [ha _ (z,y+1), ha _ (z,y), ha (z,y) (z+1,y+1)] at up
    have := lo z y
    have := hor y z
    have := hor (y+1) z
    omega
  refine ⟨fun v => g v.2 v.1, zero, ?_⟩
  rintro u v ⟨⟨⟨x,y⟩,d⟩,i,rfl,rfl⟩
  have diag : g y x - g (y+1) (x+1) = a (x+1,y+1) (x,y) := by
    have := lo x y
    have := hor y x
    have := ver (x+1) y
    omega
  cases d <;> fin_cases i <;> simp [Face.vert, offset]
  · exact hor _ _
  · exact ver _ _
  · exact diag
  · rw [ha, ← hor]; omega
  · rw [ha, ← ver]; omega
  · rw [ha, ← diag]; omega

variable {M : Type} {s : Set V} {mark : V → V → Option M}

/-- A nonempty finite grid region whose cut edges are marked consistently.
Inside we only need the following version of connectedness. -/
structure IsMarked (s : Set V) (mark : V → V → Option M) : Prop where
  ne : s.Nonempty
  finite : s.Finite
  conn (p : V → ℤ) (hp : ∀ u ∈ s, ∀ v ∈ s, Adj u v → p u = p v) :
    ∀ u ∈ s, ∀ v ∈ s, p u = p v
  symm {u v} : Adj u v → mark u v = mark v u
  cut {u v} : Adj u v → u ∈ s → v ∉ s → mark u v ≠ none
  cons (f : Face) (i j : Fin 3) :
    mark (f.vert i) (f.vert (i+1)) ≠ none →
    mark (f.vert j) (f.vert (j+1)) ≠ none →
    mark (f.vert i) (f.vert (i+1)) = mark (f.vert j) (f.vert (j+1))

private theorem IsMarked.split (h : IsMarked s mark) :
    ∃ (m : M) (p : V → ℤ), (∀ v ∈ s, p v = 1) ∧ Set.Finite (Function.support p) ∧
      ∀ ⦃u v⦄, Adj u v → p u ≠ p v → mark u v = some m := by
  classical
  obtain ⟨w, hw, hmin⟩ := exists_min_image s Prod.fst h.finite h.ne
  let b := w.1 - 1
  have out (y) : (b,y) ∉ s := by
    intro hy
    have : w.1 ≤ b := hmin _ hy
    dsimp [b] at this
    omega
  have adj : Adj (b,w.2) w := by simpa [b] using adj_horiz (b,w.2)
  obtain ⟨m, hm⟩ : ∃ m, mark (b,w.2) w = some m := by
    rw [h.symm adj]
    exact Option.ne_none_iff_exists'.mp (h.cut adj.symm hw (out w.2))
  let e (u : V) : ℤ := if u ∈ s then 1 else 0
  let a (u v : V) : ℤ := if Adj u v ∧ mark u v = some m then e v - e u else 0
  have ha (u v) : a u v = -a v u := by
    by_cases huv : Adj u v
    · simp only [a, huv, huv.symm, h.symm huv, true_and]; split <;> omega
    · simp [a, huv, show ¬Adj v u from fun hvu => huv hvu.symm]
  have h₀ (y) : a (b,y) (b,y+1) = 0 := by simp [a,e,out]
  have dif_zero {u v} (huv : Adj u v) (hu : mark u v = none) : e v = e u := by
    have iff : u ∈ s ↔ v ∈ s := by
      constructor
      · exact fun h1 => Classical.byContradiction fun h2 => h.cut huv h1 h2 hu
      · exact fun h2 => Classical.byContradiction fun h1 => h.cut huv.symm h2 h1 (h.symm huv ▸ hu)
    simp only [e, iff]
  have hc (f : Face) : a (f.vert 0) (f.vert 1) + a (f.vert 1) (f.vert 2) +
      a (f.vert 2) (f.vert 0) = 0 := by
    by_cases hy : ∃ i, mark (f.vert i) (f.vert (i+1)) = some m
    · obtain ⟨i, hi⟩ := hy
      have each (j) : a (f.vert j) (f.vert (j+1)) = e (f.vert (j+1)) - e (f.vert j) := by
        by_cases hj : mark (f.vert j) (f.vert (j+1)) = none
        · simp [a, dif_zero (f.adj j) hj]
        · have m_j := (h.cons f j i hj (by simp [hi])).trans hi
          simp [a, f.adj, m_j]
      change a _ (f.vert (0+1)) + a _ (f.vert (1+1)) + a _ (f.vert (2+1)) = 0
      rw [each 0, each 1, each 2]
      show e (f.vert 1) - _ + (e (f.vert 2) - _) + (e (f.vert 0) - _) = 0
      omega
    · have each (j) : a (f.vert j) (f.vert (j+1)) = 0 := ite_eq_right (fun ha => hy ⟨j,ha.2⟩)
      change a _ (f.vert (0+1)) + a _ (f.vert (1+1)) + a _ (f.vert (2+1)) = 0
      rw [each 0, each 1, each 2, zero_add, zero_add]
  obtain ⟨p, p₀, grad⟩ := integrate a b ha h₀ hc
  have const {u v} (huv : Adj u v) (he : e u = e v) : p v = p u := by
    rw [← sub_eq_zero, grad huv]
    simp [a, he]
  refine ⟨m, p, ?_, ?_, ?_⟩
  · intro v hv
    have hp u (hu : u ∈ s) t (ht : t ∈ s) (hut : Adj u t) : p u = p t :=
      (const hut (by simp [e,hu,ht])).symm
    rw [h.conn p hp v hv w hw]
    simpa [a,e,p₀,adj,hm,out,hw] using grad adj
  · have row {y} (hy : y ∉ Prod.snd '' s) (x : ℤ) : p (x,y) = 0 := by
      have out (x : ℤ) : (x,y) ∉ s := fun hc => hy ⟨_,hc,rfl⟩
      refine (line_constant (fun x => p (x,y)) ?_ b x).trans (p₀ y)
      intro t
      exact const (by simpa using adj_horiz (t,y)) (by simp [e,out])
    have col {x} (hx : x ∉ Prod.fst '' s) (y : ℤ) : p (x,y) = 0 := by
      obtain ⟨z,hz⟩ := (h.finite.image Prod.snd).exists_notMem
      have out (y : ℤ) : (x,y) ∉ s := fun hc => hx ⟨_,hc,rfl⟩
      refine (line_constant (fun y => p (x,y)) ?_ z y).trans (row hz x)
      intro t
      exact const (by simpa using adj_vert (x,t)) (by simp [e,out])
    apply ((h.finite.image Prod.fst).prod (h.finite.image Prod.snd)).subset
    rintro ⟨x,y⟩ hv
    exact ⟨Classical.byContradiction fun hx => hv (col hx y), Classical.byContradiction fun hy => hv (row hy x)⟩
  · intro u v huv huv'
    by_contra hn
    apply huv'
    rw [eq_comm, ← sub_eq_zero, grad huv]
    simp [a,hn]

/-- **Marked cut lemma.** One mark has edges along every ray launched from
any vertex of the region (via overlap of grid boxes). -/
theorem IsMarked.encloses (h : IsMarked s mark) (g : ℂ ≃ₜ ℂ) (δ : ℝ)
    (small : ∀ v x, g.symm x ∈ box v → dist (g (pt v)) x ≤ δ) :
    ∃ m, ∀ a ∈ s, ∀ d : ℂ, d ≠ 0 →
      ∃ (u v : V) (t : ℝ), Adj u v ∧ mark u v = some m ∧ 0 ≤ t ∧
        dist (g (pt u)) (g (pt a) + t • d) ≤ δ := by
  obtain ⟨m,p,inside,fin,step⟩ := h.split
  refine ⟨m, fun a ha d hd => ?_⟩
  let x := g (pt a)
  let ray (t : ℝ) := g.symm (x + t • d)
  let R := ray '' Ici 0
  have hc : IsPreconnected R :=
    isPreconnected_Ici.image _ (g.symm.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  by_contra! bad
  have all v t (ht : 0 ≤ t) (hv : ray t ∈ box v) : p v = 1 := by
    refine box_induction hc (fun w => p w = 1)
      ⟨ray 0, ⟨_,self_mem_Ici,rfl⟩, ?_⟩ ⟨ray t, ⟨_,ht,rfl⟩, hv⟩ ?_ (inside _ ha)
    · simpa [ray,x] using pt_mem_box a
    rintro i j hij ⟨_, ⟨r,hr,rfl⟩, hi, _⟩ pi
    by_contra pj
    have markij := step hij (by rw [pi]; exact Ne.symm pj)
    exact (bad i j r hij markij hr).not_ge (small i _ hi)
  obtain ⟨r,hr⟩ := (fin.image (fun v => dist x (g (pt v)))).bddAbove
  obtain ⟨t,ht⟩ := exists_gt (max 0 ((r + δ) / ‖d‖))
  have tpos : 0 ≤ t := le_trans (le_max_left _ _) ht.le
  obtain ⟨v,hv⟩ := exists_box (ray t)
  have mem : p v ≠ 0 := by rw [all v t tpos hv]; decide
  have close := (dist_triangle x (g (pt v)) (x + t • d)).trans
    (add_le_add (hr ⟨_,mem,rfl⟩) (small _ _ hv))
  rw [dist_comm, dist_self_add_left, norm_smul, Real.norm_of_nonneg tpos] at close
  exact (lt_of_le_of_lt (le_max_right _ _) ht).not_ge
    ((le_div_iff₀ (norm_pos_iff.mpr hd)).mpr close)

/--
Quantitative form. If each mark has diameter at most `D`, for any two vertices in
the region we get a marked edge near the first one, with error improving for pairs
whose distance approaches `D`. Use opposite rays from the two vertices.
-/
theorem IsMarked.opposed (h : IsMarked s mark) (g : ℂ ≃ₜ ℂ) (δ D : ℝ)
    (small : ∀ v x, g.symm x ∈ box v → dist (g (pt v)) x ≤ δ)
    (diam : ∀ m u v u' v', Adj u v → mark u v = some m →
      Adj u' v' → mark u' v' = some m → dist (g (pt u)) (g (pt u')) ≤ D) :
    ∃ m, ∀ a ∈ s, ∀ b ∈ s, ∃ u v, Adj u v ∧ mark u v = some m ∧
      dist (g (pt u)) (g (pt a)) + dist (g (pt a)) (g (pt b)) ≤ D + 3*δ := by
  obtain ⟨m,hits⟩ := h.encloses g δ small
  refine ⟨m, fun a ha b hb => ?_⟩
  let x := g (pt a)
  let y := g (pt b)
  obtain ⟨d,hd,ray⟩ : ∃ d : ℂ, d ≠ 0 ∧
      ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      dist (x+t • d) (y+s • (-d)) = dist x y + (t+s) * ‖d‖ := by
    obtain ⟨d,z,hd,hz,he⟩ : ∃ (d : ℂ) (z : ℝ), d ≠ 0 ∧ 0 ≤ z ∧ x-y=z • d := by
      by_cases hxy : x = y
      · exact ⟨1,0,one_ne_zero,le_rfl,by rw [hxy,sub_self,zero_smul]⟩
      · exact ⟨x-y,1,sub_ne_zero.mpr hxy,zero_le_one,(one_smul ℝ _).symm⟩
    refine ⟨d,hd,fun t s ht hs => ?_⟩
    have eq : x + t • d - (y + s • (-d)) = (z + (t+s)) • d := by
      rw [add_smul, ← he, add_smul, smul_neg]; abel
    rw [dist_eq_norm, eq, dist_eq_norm, he, norm_smul, norm_smul,
      Real.norm_of_nonneg (add_nonneg hz (add_nonneg ht hs)), Real.norm_of_nonneg hz, add_mul]
  obtain ⟨u,v,t,adj,mar,ht,close⟩ := hits a ha d hd
  obtain ⟨r,w,z,adj',mar',hz,far⟩ := hits b hb (-d) (neg_ne_zero.mpr hd)
  refine ⟨u,v,adj,mar,?_⟩
  have pair : dist (x+t • d) (y+z • (-d)) ≤ δ + D + δ :=
    (dist_triangle4 _ (g (pt u)) (g (pt r)) _).trans
      (add_le_add (add_le_add ((dist_comm _ _).trans_le close)
        (diam m u v r w adj mar adj' mar')) far)
  rw [ray _ _ ht hz] at pair
  have push : dist (g (pt u)) x ≤ δ + t * ‖d‖ := by
    refine (dist_triangle _ (x+t • d) _).trans ?_
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg ht]
    exact add_le_add close le_rfl
  change dist _ x + dist x y ≤ _
  linarith only [pair, push, mul_nonneg hz (norm_nonneg d)]

end OAI.Geometry.PlaneColoring.Grid
