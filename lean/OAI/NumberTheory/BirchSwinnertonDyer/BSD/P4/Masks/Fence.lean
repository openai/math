module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Chart.Fence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Twin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Literal mixed suppression
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks

open P2 P3.Jets Count Filter SharedCat

section
variable {P Q : Pencil} {a b : ℚ} {k : ℕ}

private def pathApply (M : Matrix (Col P a k) (Col P a k) ℂ)
    (x : Axes P a Q b k → ℂ) (ij : Axes P a Q b k) : ℂ :=
  M.mulVec (fun i => x (i,ij.2)) ij.1

private lemma pathApply_norm (M : Matrix (Col P a k) (Col P a k) ℂ)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (x : Axes P a Q b k → ℂ) :
    ‖pathApply M x‖ ≤ Fintype.card (Col P a k) * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro ij
  unfold pathApply Matrix.mulVec dotProduct
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hM _ _)).trans (norm_le_pi_norm x _)

private lemma splitNearPair {σ τ : Qbar →+* ℂ}
    {p : P.Point} {q : Q.Point} {s t D ε : ℝ} {x : Axes P a Q b k → ℂ}
    (h : NearPair σ τ k p q s t D ε x) :
    ∃ y w : Axes P a Q b k → ℂ, ‖y‖ ≤ Real.exp (k * (-D + ε)) ∧
      ‖w‖ ≤ Fintype.card (Col P a k) * ‖x - y‖ ∧
      (∀ j, JetZero P a σ k p s fun i => w (i,j)) ∧
      (∀ i, JetZero Q b τ k q t fun j => (x-y-w) (i,j)) := by
  obtain ⟨u,v,h,hu,hv⟩ := h
  let U := ((P.taylor p (P.power a k) ⌊k*s⌋₊).map σ).mulVecLin.ker
  let π := Linear.pivot U
  let y := x-u-v
  refine ⟨y, pathApply π.proj (x-y), h, pathApply_norm _ π.proj_norm _, fun j => ?_, fun i => ?_⟩
  · exact π.proj_mem (fun i => (x-y) (i,j))
  · let V := ((Q.taylor q (Q.power b k) ⌊k*t⌋₊).map τ).mulVecLin.ker
    have eq : pathApply π.proj (u+v) = u + pathApply π.proj v := by
      ext ⟨i,j⟩
      change π.proj.mulVec ((fun i => u (i,j)) + (fun i => v (i,j))) i = _
      rw [Matrix.mulVec_add, π.proj_fixed (hu j)]
      rfl
    rw [show x-y=u+v by dsimp [y]; abel, eq, add_sub_add_left_eq_sub]
    suffices (fun j => pathApply π.proj v (i,j)) ∈ V from V.sub_mem (hv i) this
    have mem : ∑ i', π.proj i i' • (fun j => v (i',j)) ∈ V :=
      V.sum_mem (fun i' _ => V.smul_mem _ (hv i'))
    convert mem using 1
    ext j
    rw [Finset.sum_apply]
    rfl

end

private def Accounts (u : Factorial) (P : ℕ → ℝ → ℝ → Prop) (L x : ℝ) : Prop :=
  (∀ n {ε ε' r r'}, ε ≤ ε' → r ≤ r' → P n ε r → P n ε' r') ∧
  0 ≤ x ∧
  ∀ r, (∀ ε, 0 < ε → ∀ᶠ n in u.f, P n ε r) → (1-r)*L ≤ x

private lemma Accounts.cut {u P L x} (h : Accounts u P L x) {r} (lt : x < (1-r)*L) :
    ∃ ε > 0, ∀ᶠ n in u.f, ¬P n ε r := by
  have := mt (h.2.2 r) lt.not_ge
  obtain ⟨ε,n⟩ := not_forall.mp this
  have b := Classical.not_imp.mp n
  exact ⟨ε,b.1,Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp b.2)⟩

private lemma Accounts.add {u P Q L x y η} (h : Accounts u P L x) (g : Accounts u Q L y)
    (hL : 0 ≤ L)
    (b : ∀ ε, 0 < ε → ∀ᶠ n in u.f, ∃ s t, s+t ≤ 1+η ∧ P n ε s ∧ Q n ε t) :
    (1 - η)*L ≤ x + y := by
  rcases hL.eq_or_lt with e|l
  · rw [← e, mul_zero]; exact add_nonneg h.2.1 g.2.1
  by_contra! lt
  obtain ⟨z,hx,hy⟩ := exists_between (lt_sub_iff_add_lt.mpr lt)
  let r := 1-z/L
  have eq : (1-r)*L = z := by rw [show 1-r=z/L from sub_sub_cancel _ _, div_mul_cancel₀ _ l.ne']
  obtain ⟨ε,he,hε⟩ := h.cut (eq.symm ▸ hx)
  obtain ⟨δ,hd,hδ⟩ := g.cut (r := 1+η-r) (by linarith)
  obtain ⟨n,u,v,s,t,le,i,j⟩ := (hε.and (hδ.and (b _ (lt_min he hd)))).exists
  rcases le_total s r with a|a
  · exact u (h.1 n (min_le_left ..) a i)
  · exact v (g.1 n (min_le_right ..) (by linarith) j)

namespace Twin

variable {F : Level} {u : Factorial} {z : Place F} {e : Qbar →+* ℂ}

variable {D : Twin} {p : Press D.program u F z e D.cols}
variable {δ : ℕ → ℝ} {x : p.Batch} {b : ℝ}

lemma fee {y w : p.Batch} (hb : 0 < b) (hd : Tendsto δ u.f (nhds 0))
    (hx : ∀ᶠ n in u.f, ∀ j, ‖x n j‖ ≤ 1)
    (hy : ∀ᶠ n in u.f, ∀ j,
      ‖y n j‖ ≤ Real.exp (n.factorial * (-b+δ n)) ∧
      ‖w n j‖ ≤ Fintype.card (Col D.s.P D.s.a n.factorial) * ‖x n j - y n j‖) :
    p.Fee w 0 := by
  have slow := (D.program.coords u F).slow.mul (.const _ 2)
  apply Press.fee_of_bound
  intro ε hε
  filter_upwards [hx, hy, hd.eventually_le_const hb, slow ε hε] with n xn yn hn hc j
  rw [zero_add]
  refine (yn j).2.trans (le_trans ?_ hc)
  push_cast
  apply mul_le_mul _ ((norm_sub_le ..).trans _) (norm_nonneg _) (by positivity)
  · exact Nat.cast_le.mpr (Fintype.card_le_of_injective
      (fun i => (D.addr n).symm (i, Classical.ofNonempty)) (fun _ _ h =>
        congrArg Prod.fst ((D.addr n).symm.injective h)))
  · rw [← one_add_one_eq_two]
    exact add_le_add (xn j) ((yn j).1.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))))

variable (hp : p.addr = D.addr)
include hp

lemma triangle {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hb : 0 < b)
    (hd : Tendsto δ u.f (nhds 0)) {i : D.s.P.Point} {r : D.t.P.Point}
    (hi : D.s.P.GoodPoint i F) (hr : D.t.P.GoodPoint r F)
    (hx : ∀ᶠ n in u.f, ∀ j, ‖x n j‖ ≤ 1)
    (hj : ∀ᶠ n in u.f, ∀ j, NearPair e e n.factorial i r s t b (δ n) (x n j))
    (h : ℝ) :
    p.Im x h ≤ Chart.triangle
      (D.program.localJet u F z false i hi)
      (D.program.localJet u F z true r hr)
      h s t b := by
  obtain ⟨y,hy⟩ := pull_choices (hj.mono fun _ hn j => splitNearPair (hn j))
  obtain ⟨w,hw⟩ := pull_choices hy
  have hx0 := Press.fee_of_unit (x := x) hx
  have hy : p.Fee y (-b) := Press.fee_of_exp hd (hw.mono fun _ hn j => (hn j).1)
  have hy0 := hy.mono (neg_nonpos.mpr hb.le)
  have hw0 : p.Fee w 0 :=
    fee (y := y) hb hd hx (hw.mono fun _ hn j => ⟨(hn j).1,(hn j).2.1⟩)
  refine (Press.Im_split hx0 hy0 h).trans
    (le_trans (sup_le_sup ?_ (Press.Im_small hb.le hy h)) (Chart.le_triangle hs ht hb.le))
  refine (Press.Im_split (hx0.sub hy0) hw0 h).trans
    ((sup_comm ..).le.trans (sup_le_sup ?_ ?_))
  · refine Press.Im_jet hw0 hi h (hw.mono fun _ hn j d => ?_)
    rw [hp]; exact (hn j).2.2.1 _
  · refine Press.Im_jet ((hx0.sub hy0).sub hw0) hr h (hw.mono fun _ hn j d => ?_)
    rw [hp]; exact (hn j).2.2.2 _

variable {I I' J : Type}
    (A : Plate D.program F false I) (B : Plate D.program F false I')
    (EA : I → Plate D.program F true J) (EB : I' → Plate D.program F true J)
    (sA : I → Set J) (sB : I' → Set J)

lemma fence {f g} (hf : 0 < f) (hg : 0 < g) (hb : 0 < b) (hd : Tendsto δ u.f (nhds 0))
    (hx : ∀ᶠ n in u.f, ∀ j, ‖x n j‖ ≤ 1)
    (hw : ∀ᶠ n in u.f, ∀ j, A.Blocked e e (fun i => (EA i).toTable) sA b f g
      n.factorial (δ n) (x n j))
    (h : ℝ) :
    p.Im x h ≤ (A.chart u z).fence (fun i => (EA i).chart u z) sA h f g b :=
  le_iInf fun i => le_iInf₂ fun j hj =>
    triangle hp (mul_pos (A.pos i) hf).le (mul_pos ((EA i).pos j) hg).le hb hd
      (A.good i) ((EA i).good j) hx (hw.mono fun _ hn k => hn k i j hj) h

omit hp in
lemma blocked_mono {f g n ε ε'} (le : ε ≤ ε') {x}
    (w : A.Blocked e e (fun i => (EA i).toTable) sA b f g n ε x) :
    A.Blocked e e (fun i => (EA i).toTable) sA b f g n ε' x := by
  intro i j hj
  obtain ⟨y,z,h,w⟩ := w i j hj
  exact ⟨y,z,h.trans (by gcongr),w⟩

private lemma account {f g} (hf : 0 < f) (hg : 0 < g) (hb : 0 < b) (h d) :
    Accounts u (fun n => A.Block B.toTable e e
      (fun i => (EA i).toTable) (fun i => (EB i).toTable) sA sB b f g n.factorial)
      (len ((D.program.run u F z).slot h d))
      (size ((D.program.run u F z).image d
        ((A.chart u z).fence (fun i => (EA i).chart u z) sA h f g b ⊓
         (B.chart u z).fence (fun i => (EB i).chart u z) sB h f g b))) := by
  refine ⟨?_, size_nonneg _, ?_⟩
  · rintro n ε ε' r r' le hr ⟨U,dim,w⟩
    refine ⟨U, le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) dim, ?_⟩
    intro x hx hx'
    exact ⟨blocked_mono A EA sA le (w x hx hx').1, blocked_mono B EB sB le (w x hx hx').2⟩
  intro r hr
  obtain ⟨x,δ,hd,hx,-,r⟩ := p.frame _ _ hr
  have bnd := hx.mono fun _ hn j => (hn j).1
  exact (r h d).trans (size_mono ((D.program.run u F z).image_mono d (le_inf
    (fence hp A EA sA hf hg hb hd bnd (hx.mono fun _ hn j => (hn j).2.1) h)
    (fence hp B EB sB hf hg hb hd bnd (hx.mono fun _ hn j => (hn j).2.2) h))))

omit hp
variable {sA sB}

public lemma strong {a : AbsPlace} (ha : a.res F = z) (he : ∀ y, ‖e y‖ = a.abs y)
    {d η} (m : A.Moves B.toTable atTop e e
      (fun i => (EA i).toTable) (fun i => (EB i).toTable) sA sB d η) :
    (A.chart u z).Strong (B.chart u z)
      (fun i => (EA i).chart u z) (fun i => (EB i).chart u z) sA sB d η := by
  obtain ⟨p,hp⟩ := Press.exists_addr (u := u) D.addr a ha he
  obtain ⟨b,hb,f,hf,g,hg,le,h⟩ := m
  exact ⟨f,hf,g,hg,b,hb,le.le, fun x =>
    (account hp A B EA EB sA sB hf hg hb x d).add
      (account hp A B EA EB sAᶜ sBᶜ hf hg hb x d) (len_nonneg _)
      fun ε pos => (h ε pos).filter_mono u.toFilter_le⟩

end Twin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
