module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF.Stock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestGeometry


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF
open P2 SharedCat

/-- A pair which can be substituted by two disjoint unary poles. -/
structure Distinct (a b : Cut Mix) : Prop where
  seam : apart a.val.1 b.val.1
  left : a.val.2.IsPin
  right : b.val.2.IsPin
  pole : apart a.val.2 b.val.2

/-- One policy funded with a pin bill. -/
structure Prepaid (s : Plan) (g : Bill) (m : ℝ) : Prop
    extends Funded s g m where
  pad : heft s.pad.val ≤ m
  ab_distinct : Distinct s.a s.b
  pr_distinct : Distinct s.pad s.r
  first : g.first.val.IsPin
  next : g.next.val.IsPin

section Shadow

/-- Exact loss estimate for a covering shadow, valid even without
compactness of the seam. -/
private lemma near_cover (S : Cut Seam) (A K : Cut Pole)
    (h : S.val.Covers A.val K.val) (k : 0 < K.val) :
    Near K (seamMix S) (poleMix A) (mass S.val - mass A.val) := by
  obtain ⟨t,t₀,tS,e,c⟩ := Seam.compact_covers S.property h
  let T : Cut Seam := ⟨t,t₀⟩
  have at' : mass A.val ≤ mass T.val := c.width_le_mu t₀ k
  have ts : mass T.val ≤ mass S.val := mass.monotone' tS
  rw [← sub_add_sub_cancel (mass S.val) (mass T.val)]
  apply Near.trans (q := seamMix T)
  · exact .symm (.inc (p := seamMix T) (q := seamMix S) ⟨tS,le_rfl⟩ (sub_nonneg.mpr ts) (by simp))
  · apply Near.symm
    refine .covers ?_ (sub_nonneg.mpr at') (by simp)
    intro I v
    rw [v.cut_seamMix,v.cut_poleMix]
    exact .covers v.ne e ((Seam.covers_pole ..).mpr ⟨A.property,K.property,c⟩)

private lemma scale_up {a t : ℝ} (na : 0 ≤ a) (nt : a ≤ t) (nz : 0 < t → 0 < a) :
    ∃ c, 1 ≤ c ∧ c * a = t := by
  rcases nt.eq_or_lt with rfl|h
  · exact ⟨1,le_rfl,one_mul _⟩
  · have p := nz (na.trans_lt h)
    exact ⟨t / a,(one_le_div p).mpr nt, div_mul_cancel₀ _ p.ne'⟩

private lemma adjust (p : Cut Mix) (A K : Cut Pole)
    (h : p.val.1.Covers A.val K.val) (k : 0 < K.val) {η : ℝ}
    (d : 2 * (mass p.val.1 - mass A.val) ≤ η)
    (nz : 0 < mass p.val.1 → 0 < mass A.val) :
    ∃ B : Cut Pole,
      Near K p (poleMix B) η ∧ mass B.val = heft p.val ∧
      ∃ c : ℝ, B.val = c • A.val + p.val.2 := by
  let S : Cut Seam := ⟨_,p.property.1⟩
  let P : Cut Pole := ⟨_,p.property.2⟩
  have a : mass A.val ≤ mass p.val.1 := h.width_le_mu S.property k
  obtain ⟨c,c₀,w⟩ := scale_up (map_nonneg mass A.property) a nz
  let D : Cut Pole := ⟨c • A.val, smul_nonneg (zero_le_one.trans c₀) A.property⟩
  have wd : mass D.val = mass p.val.1 := (Pole.width_smul ..).trans w
  refine ⟨D+P, ?_, ?_, c,rfl⟩
  · have n : Near K (poleMix A) (poleMix D) (mass p.val.1 - mass A.val) :=
      .inc (p := poleMix A) (q := poleMix D) ⟨le_rfl, le_smul_of_one_le_left A.property c₀⟩
        (sub_nonneg.mpr a) (by rw [heft_poleMix,heft_poleMix,wd]; simp)
    rw [show p = seamMix S + poleMix P from
          Subtype.ext (Prod.ext (add_zero _).symm (zero_add _).symm),
        show poleMix (D+P) = poleMix D + poleMix P from
          Subtype.ext (Prod.ext (add_zero _).symm rfl)]

    exact ((((near_cover S A K h k).trans n).mono (by rwa [two_mul] at d)).plus_right _)
  · change mass (D.val + _) = _; rw [map_add,wd]; rfl

open Filter Topology in
private lemma small_pos {L : Type} [Finite L] (f : L → ℝ) {η : ℝ} (e : 0 < η) :
    ∃ δ, 0 < δ ∧ 2*δ ≤ η ∧ ∀ i, 0 < f i → δ < f i := by
  have ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, 0 < f i → δ < f i :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hi)
  have lb : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have ub : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < η/2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by linarith))
  obtain ⟨δ,p,t,h⟩ := (lb.and (ub.and ev)).exists
  exact ⟨_,p,by linarith,h⟩

private def asMesh {w : ℝ} (t : TickRun) (h : t.pole.width = w) :
    Box.Mesh w where
  α := Fin t.n
  cell i := ⟨_,(t.tick i).nonneg⟩
  separate := t.tick_forall_apart
  widths := by
    rw [TickRun.pole] at h
    change mass (_ : Pole) = w at h; rw [map_sum] at h; exact h

private lemma substitute {L : Type} [Finite L] (p : L → Cut Mix) {w η : ℝ}
    (hw : 0 ≤ w) (e : 0 < η) :
    ∃ M : Box.Mesh w, ∀ i,
      (M.cell i).val.IsAnchor ∧
      ∃ B : L → Cut Pole,
        (∀ x, Near (M.cell i) (p x) (poleMix (B x)) η) ∧

        (∀ x, (B x).val.width = heft (p x).val) ∧
        ∀ x y, Distinct (p x) (p y) → apart (B x).val (B y).val := by
  let f (x : L) := (p x).val.1
  obtain ⟨δ,n,d,z⟩ := small_pos (mass ∘ f) e
  obtain ⟨s⟩ := exists_shadowRuns (p := f) (fun x => (p x).property.1) n 0 (fun _ : Unit => w)
  let M := asMesh (s.run ()) ((s.width ()).trans (posPart_eq_self.mpr hw))
  refine ⟨M, fun i => ⟨Tick.isAnchor _,?_⟩⟩
  let A (x : L) : Cut Pole := ⟨_,s.nonneg () i x⟩
  have a (x) : mass (A x).val = (mass (p x).val.1 - δ)⁺ := s.shadow_width () i x
  choose B near width c eq using fun x =>
    adjust (η := η) (p x) (A x) (M.cell i) (s.covers () i x) (Tick.pole_pos _)
      (by linarith [show mass (p x).val.1 - δ ≤ mass (A x).val by rw [a]; exact le_sup_left])
      (by intro n; rw [a]; exact (sub_pos.mpr (z x n)).trans_le le_sup_left)
  refine ⟨B,near,width,fun x y h => ?_⟩
  have an (x) : (A x).val.IsAnchor := s.shadow_isAnchor () i x
  have b : apart (A x).val (A y).val := s.apart_shadow_same h.seam () i
  rw [eq, eq]
  rintro (v|t)
  · simpa [an _ v] using h.pole (.inl v)
  · rcases b (.inr t) with k | k <;> simp [h.left t,h.right t,k]

end Shadow

private lemma pin_anchor {a b : Pole} (ha : a.IsPin) (hb : b.IsAnchor) : apart a b
  | .inl x => .inr (hb x)
  | .inr x => .inl (ha x)

variable {J : Type} [Fintype J]
variable {s : J → Plan} {g : J → Bill}

private lemma bars {w η : ℝ} {m : J → ℝ}
    (ok : ∀ x, Prepaid (s x) (g x) (m x))
    (hw : 0 ≤ w) (e : 0 < η) :
    ∃ M : Box.Mesh w, ∀ i x, ∃ b : Bar,
      b.Scaled (m x) ∧ Plan.Near (M.cell i) (s x) b.plan η ∧
      (g x).Fresh (M.cell i) := by
  let p : J × Bool × Bool → Cut Mix
    | (x,true,true) => (s x).pad
    | (x,true,false) => (s x).r
    | (x,false,true) => (s x).a
    | (x,false,false) => (s x).b
  obtain ⟨M,r⟩ := substitute p hw e
  refine ⟨M,fun i x => ?_⟩
  obtain ⟨a,B,n,u,d⟩ := r i
  let l := (x,true,true)
  let r := (x,true,false)
  let f := (x,false,true)
  let t := (x,false,false)
  have h := ok x
  refine ⟨⟨B l,B f,B t,B r⟩, ?_, ⟨n l,n f,n t,n r⟩,
    pin_anchor h.first a, pin_anchor h.next a⟩
  refine ⟨d f t h.ab_distinct, Apart.symm (d l r h.pr_distinct), ?_, ?_, ?_⟩
  · simp only [u]; exact h.ab
  · exact (u r).trans h.r
  · exact (u l).le.trans h.pad

variable {K : Cut Pole}

lemma fresh_total (h : ∀ x, (g x).Fresh K) : apart K.val (total g).val := by
  apply Box.apart_sum
  intro x _
  change apart K.val ((g x).first.val + (g x).next.val)
  apply Apart.symm
  rw [Pole.apart_mul, add_mul, Pole.apart_mul.mp (h x).first, Pole.apart_mul.mp (h x).next, zero_add]

/-- Production of a truthful stock from prepaid policies. -/
theorem truthful {v : Panel ℝ J} {r : Pole} {D : Box ℝ r}
    (w : (D v.i).width = K.val.width)
    (ok : ∀ x, Prepaid (s x) (g x) (D (v.j x)).width)
    (fresh : ∀ x, (g x).Fresh K)
    {η : ℝ} (e : 0 < η) :
    ∃ T : Stock v D, T.mark = K ∧ T.Truth s g η := by
  let E := D.higher v.i (total g)
  have sl : Box.Slice v.i K (total g) D E :=
    ⟨.higher ..,fresh_total fresh,w⟩
  have hw : 0 ≤ (E v.i).width := by
    rw [sl.on_axis, Pole.width_add, w]
    exact add_nonneg (map_nonneg mass K.property) (map_nonneg mass (total g).property)
  obtain ⟨M,b⟩ := bars ok hw e
  choose bar u n f using b
  exact ⟨⟨_,_,_,sl,M,bar,u⟩,rfl,rfl,fun x => (ok x).toFunded,fresh,n,f⟩

lemma Bill.fee_nonneg (b : Bill) : 0 ≤ b.fee.val.width := map_nonneg mass b.fee.property

lemma total_width (g : J → Bill) :
    (total g).val.width = ∑ x, (g x).fee.val.width := by
  change mass (total g).val = _
  rw [total,Box.val_sum,map_sum]; rfl

open _root_.CategoryTheory CategoryTheory
variable {C : P4.Context} {v : Panel ℝ J} {D : C.R.Rect}

/-- Arbitrarily good approximation by stocks with a specified root width. -/
theorem Scene.approximate
    {q : J → End (C.specs.obj D)}
    (scene : Scene v K s q)
    (w : (D v.i).width = K.val.width)
    {δ : ℝ} (d : 0 < δ)
    (ok : ∀ x, Prepaid (s x) (g x) (D (v.j x)).width)
    (fresh : ∀ x, (g x).Fresh K) :
    ∃ T : Stock v D,
      (T.ceiling v.i).width = (D v.i).width + ∑ x, (g x).fee.val.width ∧
      C.R.rankA.raw (nprod Finset.univ q - T.path C.specs) ≤
        δ := by
  let m := (D v.i).width + (total g).val.width
  let k := scale C D J * m
  have p : 0 < |k| + 1 := by positivity
  let η := δ / (|k| + 1)
  have e : 0 < η := div_pos d p
  have low : k * η ≤ δ := (mul_le_mul_of_nonneg_right
    (show k ≤ |k| + 1 by linarith [le_abs_self k]) e.le).trans_eq (mul_div_cancel₀ δ p.ne')

  obtain ⟨T,h,u⟩ := truthful w ok fresh e
  have c : (T.ceiling v.i).width = m := by rw [T.slice.on_axis,Pole.width_add,u.bill]
  subst K
  rw [← total_width]
  refine ⟨T,c,(scene.compare e.le u).trans ?_⟩
  rw [Stock.loss,c,← mul_assoc]
  exact low

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF
