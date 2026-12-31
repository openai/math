module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Radial

/-!
# Global rewrites

Following the quadrant argument (Synthetic II around lines 12594
of supplied TeX), with leakage eliminated by compactness. Rewrites
on the full Laurent module to any chosen gate interval; triangular
for pair subtotal, hence total.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Radial

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι)
  {i j k l : ι} {s : ι → ℝ} {a b r t : ℝ} {x y : X}

theorem top_K (h : i ≠ j) (hr : r ≤ 0) : D.K i j r = ⊤ := by
  refine top_unique (fun x _ => ?_)
  obtain ⟨s, hs⟩ := D.cover x
  obtain ⟨y, hy, he⟩ := D.send h r hs
  have z := hy.right.zero fun _ hp =>
    not_lt.mpr ((add_le_of_nonpos_right hr).trans hp.1) hp.2
  exact SModEq.zero.mp (z ▸ he)

private theorem backsteps (P : ℝ → Prop) {δ : ℝ} (h : 0 < δ) (l u : ℝ)
    (base : ∀ b, l ≤ b → u ≤ b → P b)
    (step : ∀ b, l ≤ b → b < u → P (b + δ) → P b) : P l := by
  obtain ⟨n, hn⟩ := Archimedean.arch (u - l) h
  suffices ∀ b, l ≤ b → u ≤ b + n • δ → P b from
    this l le_rfl (sub_le_iff_le_add'.mp hn)
  clear hn
  induction n with
  | zero => simpa using base
  | succ n ih =>
    intro b hl hu
    rcases lt_or_ge b u with hb|hb
    · exact step b hl hb (ih _ (by linarith) (by rwa [succ_nsmul', ← add_assoc] at hu))
    · exact base _ hl hb

private theorem update [DecidableEq ι] (hx : D.On x (quad s)) (ha : D.On x (high (axis i) a)) :
    D.On x (quad (Function.update s i a)) := by
  refine (hx.inter ha).mono (fun p hp k => ?_)
  by_cases e : k = i
  · rw [e, Function.update_self]; exact hp.2
  · rw [Function.update_of_ne e]; exact hp.1 k

omit [Fintype ι] in
private theorem leUpdate [DecidableEq ι] (h : s i ≤ a) : s ≤ Function.update s i a := by
  intro k
  by_cases e : k = i
  · rwa [e, Function.update_self]
  · rw [Function.update_of_ne e]

theorem send_up (h : i ≠ j) (r : ℝ) (hx : D.On x (quad s)) {v}
    (hv : D.On x (high (duo i j) v)) :
    ∃ y, D.On y (quad s ∩ gate i (s i) r) ∧ x ≡ y [SMOD D.K i j r] ∧
      D.On y (high (duo i j) v) := by
  classical
  rcases le_total r 0 with hr|hr
  · rw [D.top_K h hr]
    exact ⟨0, D.on_zero _, SModEq.top, D.on_zero _⟩
  -- Goal: membership in N. It suffices modulo thin leakage.
  let K := D.part (quad s) ⊓ D.K i j r
  let H := quad s ∩ high (duo i j) v
  let G := D.part (H ∩ gate i (s i) r)
  let N := K ⊔ G
  have hN : Solid N := (D.solid_K s i j r).sup
    (D.solid_part (s := s) (fun _ hp => hp.1.1))
  suffices x ∈ N by
    obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp this
    have hh := D.mem_part.mp hy
    exact ⟨y, hh.left.left.inter hh.right,
      SModEq.sub_mem.mpr (by rw [add_sub_cancel_right]; exact hz.2), hh.left.right⟩
  apply D.thin hN.shut (D.solid s) (cont_duo i j) v
  intro u hu
  let L := D.part (quad s) ⊓ D.part (strip (duo i j) u v)
  let M := N ⊔ L
  have hK : K ≤ M := le_sup_left.trans le_sup_left
  have hG : G ≤ M := le_sup_right.trans le_sup_left
  have hL : L ≤ M := le_sup_right
  -- In any stronger quadrant with corner threshold ≥ u, membership
  -- reduces to the i-gate part (plus leakage).
  have push {a b} (ha : s i ≤ a) (hb : s j ≤ b) (hab : u ≤ a + b + r)
      (ih : ∀ y, D.On y H → D.On y (gate i a r) → y ∈ M)
      {y : X} (hy : D.On y H) (hi : D.On y (high (axis i) a))
      (hj : D.On y (high (axis j) b)) : y ∈ M := by
    let t := Function.update (Function.update s j b) i a
    have ht : D.On y (quad t) := D.update (D.update hy.left hj) hi
    have hle : s ≤ t :=
      (leUpdate hb).trans (leUpdate (by rwa [Function.update_of_ne h]))
    obtain ⟨z, hz, he⟩ := D.send h r ht
    rw [show t i = a by simp [t]] at hz
    have hzs := hz.left.quad hle
    have hd := SModEq.sub_mem.mp he
    rw [← sub_add_cancel y z]
    refine M.add_mem (hK ⟨(hy.left.sub hzs).mem, hd⟩) ?_
    have hc := D.corner (ht.sub hz.left) hd
    rw [show t i = a by simp [t], show t j = b by simp [t,h.symm]] at hc
    have hzu := (hy.right.hi hu.le).sub (hc.hi hab)
    rw [sub_sub_cancel] at hzu
    rw [← D.split (cont_duo i j) v z]
    exact M.add_mem (hL ⟨(hzs.cut _).mem, ((hzu.cut _).inter (D.on_cut ..)).mem⟩)
      (ih _ ((hzs.cut _).inter (D.on_cut ..)) (hz.right.cut _))
  -- Thus it suffices to push up the j-bound.
  let P (b : ℝ) := ∀ y, D.On y H → D.On y (high (axis j) b) → y ∈ M
  suffices P (s j) from this _ (hx.inter hv) (hx.axis j)
  apply backsteps P (sub_pos.mpr hu) (s j) (u - r - s i)
  · intro b hb hbu y hy hj
    exact push le_rfl hb (by linarith)
      (fun _ h₁ h₂ => hG (h₁.inter h₂).mem) hy (hy.left.axis i) hj
  · intro b hb hbu ih y hy hj
    let a := u - r - b
    -- Low i implies an improved j bound.
    have ok {z} (hz : D.On z H) (hi : D.On z (low (axis i) (a+r))) : z ∈ M := by
      refine ih z hz ((hz.right.inter hi).mono ?_)
      simp only [Set.subset_def, mem_high, duo_apply, Set.mem_inter_iff, mem_low, axis_apply]
      rintro p ⟨hp,hp'⟩
      dsimp [a] at hp'
      linarith
    rw [← D.split (cont_axis i) a y]
    exact M.add_mem
      (ok (hy.cut _) ((D.on_cut ..).lo (le_add_of_nonneg_right hr)))
      (push (show s i ≤ a by unfold a; linarith) hb (by unfold a; linarith)
        (fun _ h₁ h₂ => ok h₁ h₂.right) (hy.cut _) (D.on_cut ..) (hj.cut _))

theorem send_global (h : i ≠ j) (r a : ℝ) {v} (hx : D.On x (high (duo i j) v)) :
    ∃ y, D.On y (gate i a r) ∧ x ≡ y [SMOD D.K i j r] ∧
      D.On y (high (duo i j) v) := by
  classical
  obtain ⟨s, hs⟩ := D.cover x
  let b := min (s j) (v - a - r)
  let t := Function.update s j b
  have ht : D.On x (quad t) := D.update hs ((hs.axis j).hi (min_le_left ..))
  rw [duo_comm] at hx
  obtain ⟨z, hz, he, hzv⟩ := D.send_up h.symm r ht hx
  rw [D.sym] at he
  rw [duo_comm] at hzv
  rw [show t j = b from Function.update_self ..] at hz
  have ha : D.On z (high (axis i) a) := by
    refine (hzv.inter hz.right.right).mono ?_
    simp only [Set.subset_def, mem_high, duo_apply, Set.mem_inter_iff, mem_low, axis_apply]
    rintro p ⟨hp,hp'⟩
    linarith [show b ≤ v - a - r from min_le_right ..]
  obtain ⟨y, hy, hy', hyv⟩ := D.send_up h r (D.update hz.left ha) hzv
  rw [Function.update_self] at hy
  exact ⟨y, hy.right, he.trans hy', hyv⟩

theorem rewrite_exists (i j : ι) (r a : ℝ) :
    ∃ F : Module.End E.R X, ∀ x, F x ≡ x [SMOD D.K i j r] ∧
      (i ≠ j → D.On (F x) (gate i a r)) := by
  rcases eq_or_ne i j with rfl|h
  · exact ⟨1, fun _ => ⟨.rfl, fun h => (h rfl).elim⟩⟩
  have ex (x) : ∃ y, D.On y (gate i a r) ∧ y ≡ x [SMOD D.K i j r] := by
    obtain ⟨s, hs⟩ := D.cover x
    have hv : D.On x (high (duo i j) (s i + s j)) :=
      hs.mono (fun _ hp => add_le_add (hp i) (hp j))
    obtain ⟨y,hy,he,_⟩ := D.send_global h r a hv
    exact ⟨y,hy,he.symm⟩
  choose f hf he using ex
  let F : Module.End E.R X := {
    toFun := f
    map_add' := fun x y =>
      D.unique (hf _) ((hf x).add (hf y)) ((he _).trans ((he x).add (he y)).symm)
    map_smul' := fun c x =>
      D.unique (hf _) ((hf x).smul c) ((he _).trans ((he x).smul c).symm)
  }
  exact ⟨F, fun x => ⟨he x, fun _ => hf x⟩⟩

/-- Global rewrite into the width-`r` gate at `i` with start `a`.
For a repeated axis, this is identity. -/
def R (i j : ι) (r a : ℝ) := (D.rewrite_exists i j r a).choose

theorem mod_R (i j r a x) : D.R i j r a x ≡ x [SMOD D.K i j r] :=
  ((D.rewrite_exists ..).choose_spec x).1

theorem gate_R (h : i ≠ j) (r a x) : D.On (D.R i j r a x) (gate i a r) :=
  ((D.rewrite_exists ..).choose_spec x).2 h

@[simp] theorem self_R (i r a) : D.R i i r a = 1 := by
  ext x; simpa [D.selfK] using D.mod_R i i r a x

theorem eq_R (hy : D.On y (gate i a r)) (h : x ≡ y [SMOD D.K i j r]) :
    D.R i j r a x = y := by
  have e := (D.mod_R i j r a x).trans h
  rcases eq_or_ne i j with rfl|hne
  · simpa only [D.selfK, SModEq.bot] using e
  exact D.unique (D.gate_R hne ..) hy e

theorem fix_R (j) (hx : D.On x (gate i a r)) : D.R i j r a x = x := D.eq_R hx .rfl

theorem zero_R : D.R i j r a x = 0 ↔ x ∈ D.K i j r := by
  rw [← SModEq.zero]
  exact ⟨fun h => h ▸ (D.mod_R i j r a x).symm, D.eq_R (D.on_zero _)⟩

theorem congr_R : D.R i j r a x = D.R i j r a y ↔ x ≡ y [SMOD D.K i j r] := by
  rw [← sub_eq_zero, ← map_sub, D.zero_R, SModEq.sub_mem]

theorem shut_K (i j r) : Shut (D.K i j r) := by
  rw [← show (D.R i j r 0).ker = _ from Submodule.ext (fun _ => D.zero_R)]
  exact shut_ker _

theorem quad_R (i j r) (hx : D.On x (quad s)) :
    D.On (D.R i j r (s i) x) (quad s) := by
  rcases eq_or_ne i j with rfl|h
  · rw [D.self_R]; exact hx
  obtain ⟨y,hy,he⟩ := D.send h r hx
  rw [D.eq_R hy.right he]
  exact hy.left

theorem watch_R (hi : k ≠ i) (hj : k ≠ j) {r a} :
    D.Watches (D.R i j r a) (axis k) := by
  refine D.watches_of_low (cont_axis k)
    (fun b => ⟨D.mask_low (cont_axis k) b, fun x => ?_⟩)
  rcases eq_or_ne i j with rfl|h
  · rw [D.self_R]; rfl
  refine D.eq_R ((D.gate_R h ..).cut _) ?_
  rw [SModEq.sub_mem, ← map_sub]
  exact D.cut_K hi hj _ (SModEq.sub_mem.mp (D.mod_R ..).symm)

theorem watches_R {S : Finset ι} (hi : i ∉ S) (hj : j ∉ S) {r a} :
    D.Watches (D.R i j r a) (subtotal S) :=
  D.covered.sum (fun _ hk => D.watch_R (ne_of_mem_of_not_mem hk hi) (ne_of_mem_of_not_mem hk hj))

theorem rest_R : D.Watches (D.R i j r a) (rest i j) :=
  D.watches_R (by simp) (by simp)

theorem duo_R : D.Ascends (D.R i j r a) (duo i j) := by
  refine ⟨cont_duo .., fun b x hx => ?_⟩
  rcases eq_or_ne i j with rfl|h
  · rw [D.self_R]; exact hx
  obtain ⟨y,hy,he,hb⟩ := D.send_global h r a hx
  rw [D.eq_R hy he]
  exact hb

theorem subtotal_R {S : Finset ι} (hi : i ∈ S) (hj : j ∈ S) :
    D.Ascends (D.R i j r a) (subtotal S) := by
  rcases eq_or_ne i j with rfl|h
  · rw [D.self_R]
    exact ⟨cont_subtotal S, fun _ _ hx => hx⟩
  rw [← duo_subtotal h hi hj]
  exact D.duo_R.add (D.watches_R (by simp) (by simp)).up

theorem total_R : D.Ascends (D.R i j r a) total :=
  D.subtotal_R (Finset.mem_univ _) (Finset.mem_univ _)

theorem preserve_R (hk : i ≠ k) (hl : i ≠ l) (hx : x ∈ D.K k l t) :
    D.R i j r a x ∈ D.K k l t := by
  rcases eq_or_ne i j with rfl|h
  · rw [D.self_R]; exact hx
  rcases eq_or_ne k l with rfl|hkl
  · rw [D.selfK, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  -- Rewrite along the other edge first on the correction term,
  -- choosing its leaf different from both i,j.
  let y := D.R i j r a x
  have aux {k l : ι} (hk : i ≠ k) (hj : j ≠ k) (hl : i ≠ l) (hkl : k ≠ l)
      (hx : x ∈ D.K k l t) : y ∈ D.K k l t := by
    obtain ⟨s, hs⟩ := D.cover (y-x)
    obtain ⟨z,hz,hg,he⟩ := D.send_K hkl hk.symm hj.symm t hs
      (SModEq.sub_mem.mp (D.mod_R ..))
    have eq := D.eq_R hg he
    rw [map_sub, D.zero_R.mpr hx, sub_zero] at eq
    subst z
    exact D.zero_R.mp (D.separate ((D.watch_R hk hl).on (D.gate_R h ..)) hz)
  rcases eq_or_ne j k with rfl|hne
  · rw [D.sym] at hx ⊢
    exact aux hl hkl hk hkl.symm hx
  · exact aux hk hne hl hkl hx

end Radial
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
