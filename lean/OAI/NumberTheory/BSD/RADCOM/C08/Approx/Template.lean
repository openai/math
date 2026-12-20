module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Contest
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Chart
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Stock

/-!
# Supporting a star solution on finite words
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

open Chart Word Set

omit [C.FlatRects] [Ready C] in
private lemma chart_exists {v : Word C} {p : Cyl C} (pv : p ∈ v.has)
    (id : IsIdempotentElem p) :
    ∃ X : C.Ob, ∃ x : Chart X, x.word = v ∧ x.e = p := by
  obtain ⟨f,rfl⟩ := pv
  have ff : f.arr ⊚ f.arr = f.arr :=
    congrArg Hom.arr (show f*f = f from v.cyl_injective ((map_mul ..).trans id))
  let i := v.ob.incl f.arr.im
  have ti := v.ob.incl_on f.arr.im
  change i :ₒ _ ⟶ _ at ti
  have mi : i.Mono := mono_incl ..
  have e : f.arr.im = i.im := (im_incl (by wt)).symm
  obtain ⟨g,tg,h⟩ := (exists_comp_eq_iff mi (by wt)).mpr e.le
  have r : g ⊚ i = (v.ob.sub f.arr.im).id := by
    apply mi.cancel (by wt) (by wt)
    rwₒ [comp_id, ← comp_assoc, h]
    refine Arr.ext (by wt) (by wt) fun x => ?_
    obtain ⟨y, -, hy⟩ := Arr.mem_im.mp (e.symm.le (i.apply_mem_im x))
    rw [comp_apply, ← hy, ← comp_apply, ff]
  let z : Chart (v.ob.sub f.arr.im) := ⟨v,i,g,ti,by wt,r⟩
  exact ⟨_,z,rfl,congrArg v.cyl (Hom.ext ((z.lift_one).trans h))⟩

/-- Chart for a corner, including enough letters within the palette.
Avoid distinguished letter; add a fresh spectator letter to scale. -/
private lemma scaled (B : Corner (Cyl C)) (u : Word C)
    {s : Set ℕ} (sub : B.zone ⊆ s) (ne : s.Nonempty)
    (a : Letter C) (avoid : a.color ∉ B.zone)
    {r : ℝ} (pr : 0 < r) :
    ∃ X : C.Ob, ∃ x : Chart X, X.rk = r ∧ x.e = B.p ∧
      x.word.colors ⊆ s ∧ a ∉ x.word.set ∧
      ∀ b ∈ u.set, b.color ∈ s → b ≠ a → b ∈ x.word.set := by
  obtain ⟨v,h,p⟩ := B.on
  obtain ⟨w,e⟩ := Word.of_set
    (v.fin.union ((u.fin.inter_of_left (Letter.color ⁻¹' s)).sdiff (t := {a})))
  have vw : v ≤ w := by rw [le_iff,e]; exact subset_union_left
  have aw : a ∉ w.set := by
    rw [e]; exact fun hx => hx.elim (fun hv => avoid (h ⟨_,hv,rfl⟩)) (fun hx => hx.2 rfl)
  have hw : w.colors ⊆ s := by
    rintro _ ⟨b,hb,rfl⟩
    rw [e] at hb
    exact hb.elim (fun hv => sub (h ⟨_,hv,rfl⟩)) (fun hx => hx.1.2)
  obtain ⟨X,x,wx,ex⟩ := chart_exists (has_mono vw p) B.idem
  subst w
  have xp : 0 < X.rk := by
    have hx := x.mass_cut
    rw [Chart.cut, ex, mass_im, eq_div_iff x.word.pos.ne'] at hx
    rw [← hx]; exact mul_pos B.pos x.word.pos
  obtain ⟨Y,yr⟩ := Ready.scale (C := C) _ (div_pos pr xp)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨n,fresh⟩ := ((x.word.fin.insert a).image Letter.idx).exists_notMem
  let b : Letter C := ⟨i,n,Y, yr.symm ▸ div_pos pr xp⟩
  have nb : b ∉ insert a x.word.set := fun hb => fresh ⟨_,hb,rfl⟩
  have d : x #⊥ Chart.full (single b) :=
    show Disjoint _ (single b).set from by
      rw [set_single, disjoint_singleton_right]
      exact fun hb => nb (.inr hb)
  refine ⟨_, x ⋈ₒ Chart.full (single b), ?_, ?_, ?_, ?_⟩
  · change (X*Y).rk = _
    rw [rk_mul, yr, mul_div_cancel₀ _ xp.ne']
  · rw [join_e, ex, full_e, mul_one]
  · change (x.word.join (single b) d).colors ⊆ _
    rw [colors_join]
    exact union_subset hw (by simpa [colors,b])
  · change a ∉ (x.word.join (single b) d).set ∧
      ∀ l ∈ u.set, _ → _ → l ∈ (x.word.join (single b) d).set
    rw [set_join,set_single]
    refine ⟨fun h => h.elim aw (fun h => nb (.inl (Eq.symm h))), fun l hl hs ne => .inl ?_⟩
    rw [e]
    exact .inr ⟨⟨hl,hs⟩, ne⟩

variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}

variable {M : Contest C t} {I : Type} [LinearOrder I] {G : Web I t.d}
  {W : Arena M.input G} {η : ℝ} {S : Solution W η}

def Contest.point (M : Contest C t) (y : ℕ) : Chart M.X :=
  Chart.full (M.vertex y)

/-- Template for a core and a wing spectator. -/
structure Template (M : Contest C t) {W : Arena M.input G} (S : Solution W η) where
  A : C.Ob
  F : C.Ob
  rkA : A.rk = M.X.rk
  rkF : F.rk = M.X.rk⁻¹
  a : Chart A
  f : Chart F
  colors_a : a.word.colors ⊆ S.A.zone
  colors_f : f.word.colors ⊆ S.side
  ea : a.e = S.A.p
  ef : f.e = S.r
  d₁ : M.point S.y #⊥ f
  d₂ : a #⊥ M.point S.y ⋈ₒ f
  d : (A * (M.X * F)).End
  plays : (a ⋈ₒ (M.point S.y ⋈ₒ f)).Plays d S.d

section
omit [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

omit [C.Rectangle] in
lemma Contest.point_set (M : Contest C t) (y) :
    (M.point y).word.set = {M.atom y} := set_single ..

omit [C.Rectangle] in
lemma Contest.point_colors (M : Contest C t) (y) :
    (M.point y).word.colors = {y} := by
  rw [colors, M.point_set, image_singleton]; rfl

omit [C.Rectangle] in
lemma Contest.point_move (M : Contest C t) (σ) (y) :
    (M.point y).move σ = M.point (σ y) :=
  Chart.ext _ rfl rfl rfl

lemma Contest.point_e (M : Contest C t) (y) : (M.point y).e = 1 := full_e _

lemma Contest.point_pair {y z} (h : y ≠ z) (f) :
    ((M.point y).join (M.point z) (M.apart h)).Plays f (M.op y z f) := by
  rw [M.op_eq h]
  have k := full_plays ((M.vertex y).join _ (M.apart h)) f
  rw [← join_full] at k
  exact k
end

lemma Template.exists_template (S : Solution W η) : Nonempty (Template M S) := by
  obtain ⟨u,cu,hu⟩ := S.star.locD
  have avoid : S.y ∉ S.A.zone := disjoint_right.mp S.star.apart S.star.has
  obtain ⟨A,a,rkA,ea,ca,_,ha⟩ :=
    scaled S.A u Subset.rfl ⟨_, S.nice.mem S.j⟩ (M.atom S.y) avoid M.pos
  obtain ⟨F,f,rkF,ef,cf,af,hf⟩ :=
    scaled S.B u sdiff_subset ⟨_, S.star.has⟩ (M.atom S.y)
      (fun h => h.2 rfl) (inv_pos.mpr M.pos)
  have d₁ : M.point S.y #⊥ f := by
    rw [Chart.Apart, M.point_set, disjoint_singleton_left]; exact af
  have d₂ : a #⊥ M.point S.y ⋈ₒ f := by
    rw [apart_join_r]; constructor
    · apply Word.disjoint_colors
      rw [M.point_colors]
      exact S.star.apart.mono ca (singleton_subset_iff.mpr S.star.has)
    · exact Word.disjoint_colors (S.star.apart.mono ca cf)
  let z := a ⋈ₒ (M.point S.y ⋈ₒ f)
  have le : u ≤ z.word := by
    change u ≤ a.word.join ((M.point S.y).word.join f.word d₁) d₂
    rw [le_iff, set_join, set_join, M.point_set]
    intro l hl
    by_cases h : l = M.atom S.y
    · exact .inr (.inl h)
    · exact (cu ⟨l,hl,rfl⟩).elim (fun hc => .inl (ha l hl hc h))
        (fun hc => .inr (.inr (hf l hl hc h)))
  have k : z.cut.map S.d ≤ z.cut := by
    unfold z
    rw [join_cut, Chart.cut, Chart.cut, join_e, ea, M.point_e, one_mul, ef]
    exact S.star.preserve
  obtain ⟨d,plays⟩ := z.realize (has_mono le hu) k
  exact ⟨⟨A,F,rkA,rkF,a,f,ca,cf,ea,ef,d₁,d₂,d,plays⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
