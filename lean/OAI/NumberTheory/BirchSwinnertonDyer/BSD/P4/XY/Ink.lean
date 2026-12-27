module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BetaPage
import OAI.NumberTheory.BirchSwinnertonDyer.Tag

/-!
# Code tests

Inscribed columns are in the page code. And if their labels mark a basis,
they retain the full scalar input multiplicity modulo two (at a sufficiently
long pane).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Filter Log P2 Bead Y

variable {C : Context} {B : Bead C} {V : Primary} {P Q : Width} {h : ℝ} {k : ℕ}

section Sensor

open WX.Box Scroll

variable (D : B.Day)

lemma hour_mono (le : P ≤ Q) : D.date P ≤ D.date Q :=
  (tw D.k).monotone ((master C).twist_mono le)

lemma page_peer_go {w} (A : Book C B.toSpec w) (hp : B.top w ≤ P) (le : P ≤ Q) :
    (D.pageView A hp).peer (D.pageView A (hp.trans le))
      ((Γ (D.house w)).go (hour_mono D le)) =
    D.red.map ((A.go hp le).raw B.x) :=
  peer_lamp D.k ((master C).sheetSolid w) ((master C).sheetSolid w)
    (A.rep hp) (A.rep (hp.trans le)) (A.rel_go hp le)
    (tracks_go D.k ((master C).sheetTray w) ((master C).sheetSolid w)
      ((master C).twist_mono le))

lemma wire_peer_go (hp : B.roofS ≤ P) (le : P ≤ Q) :
    (D.pageView B.bookS hp).peer (D.pageView B.bookS (hp.trans le))
      ((Γ (D.house 1)).go (hour_mono D le)) = D.red.map (B.moreWire le) := by
  rw [page_peer_go D _ _ le]
  unfold bookS
  rw [wireBook_go]
  rfl

def pen (hs : B.roofS ≤ P) (hp : B.roof V ≤ P) (i : V.obj.ι) :
    D.red.obj (B.wireSec P) ⟶ D.red.obj (B.sec V P) :=
  D.inkPeer V hs hp i

/-- Sensor Betti column commutes with width increase. -/
lemma ink_go (hs : B.roofS ≤ P) (hp : B.roof V ≤ P) (le : P ≤ Q) (i) :
    pen D hs hp i ≫ D.red.map (pageGo B V hp le) =
    D.red.map (B.moreWire le) ≫ pen D (hs.trans le) (hp.trans le) i :=
  Viewer.peer_go _ _ _ _ (D.inkSense V [] i) (wire_peer_go D hs le)
    (page_peer_go D (B.book V) hp le)

/-- Write one Galois-coded vector as a page read after inking. -/
lemma ink_read (hs : B.roofS ≤ Q) (hq : B.roof V ≤ Q) (hh : Q infinity ≤ h)
    {v i φ} (hc : V.Codes D.p D.n v i φ) :
    (∑ l, v l • pen D hs hq l) ≫ D.red.map (pageRead B V Q hq h k i) =
    D.red.map (wireRead B Q h k ≫ B.paneSector h k φ) := by
  let le := le_atHeight Q h
  have hpen : (∑ l, v l • pen D hs hq l) ≫ D.red.map (pageGo B V hq le) =
      D.red.map (B.moreWire le) ≫ (∑ l, v l • pen D (hs.trans le) (hq.trans le) l) := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, ink_go]
  rw [pageRead, wireRead, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    ← Category.assoc, hpen, Category.assoc, Category.assoc]
  exact congrArg (D.red.map (B.moreWire le) ≫ ·) (D.peer_print V (hs.trans le)
    (hq.trans le) (atHeight_inf hh) k hc)

end Sensor

variable {A : Raw C.R.A} {e : V.obj.ι → (A ⟶ B.paneObj h k)}
  {ℓ : V.obj.ι → (B.paneObj h k ⟶ A)}

/-- Inscription lands in the page code: exhibit an input to the expansion,
then use the given decoder to recover it. -/
public theorem Recorded.onCode {T : Raw C.R.A} {x : V.obj.ι → (T ⟶ B.paneObj h k)}
    (hx : Recorded B V Q h k x)
    (hs : B.roofS ≤ Q) (hq : B.roof V ≤ Q) (hh : Q infinity ≤ h)
    (he : IsPageRead B V Q hq h k e) (hr : ∑ i, e i ≫ ℓ i = 𝟙 _) :
    OnCode k e ℓ x := by
  let F := red C.R (2^k)
  obtain ⟨u, hx⟩ := hx
  have hex : ∃ z : F.obj T ⟶ F.obj A, ∀ i, z ≫ F.map (e i) = F.map (x i) := by
    induction hx with
    | single u v _ φ code =>
      let D : B.Day := ⟨dyad, k⟩
      obtain ⟨f, hf⟩ := he
      let a : F.obj (B.wireSec Q) ⟶ F.obj (B.sec V Q) := ∑ l, v l • pen D hs hq l
      have ha (i) : a ≫ F.map (pageRead B V Q hq h k i) =
          F.map (wireRead B Q h k ≫ B.paneSector h k (φ i)) :=
        ink_read D hs hq hh (code i)
      refine ⟨F.map u ≫ a ≫ F.map f.hom, fun i => ?_⟩
      rw [Category.assoc, Category.assoc, ← F.map_comp, hf, F.map_comp u, ha]
    | sum _ ih =>
      choose z hz using ih
      exact ⟨∑ j, z j, fun i => by rw [Preadditive.sum_comp, F.map_sum]; simp only [hz]⟩
  obtain ⟨z, hz⟩ := hex
  have hdec : F.map (decode ℓ x) = z := by
    unfold decode
    simp_rw [F.map_sum, F.map_comp, ← hz, Category.assoc, ← F.map_comp, ← Preadditive.comp_sum]
    rw [← F.map_sum, hr, F.map_id, Category.comp_id]
  intro i
  rw [F.map_comp, hdec, hz]

section Wire

open P3

lemma moreWire_split (B : Bead C) (le : P ≤ Q) : IsSplitMono (B.moreWire le) := by
  let inc := Pole.uniform_le.mpr le
  have := Lens.go_splitMono (C.R.binary_sWire B.axis) inc
  exact inferInstanceAs (IsSplitMono ((RawOver.forget _).map (B.wire.go inc)))

lemma expandS_split (B : Bead C) (hh : Q infinity = h) :
    ∀ᶠ k in atTop, IsSplitMono (B.expandS Q h k) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (totalPole Q).width)]
    with k hk
  have hm : (pane h k).Matches (totalPole Q) := by
    intro x _
    rw [total_lab, pane_hi, hh]
  have := Lens.read_splitMono (C.R.binary_sWire B.axis) hm.lens
    (by simpa [pane, Pole.mass_eq_width] using hk)
  exact inferInstanceAs (IsSplitMono ((RawOver.forget _).map
    ((pane h k).lens.read B.wire (totalPole Q))))

public theorem wire_split (B : Bead C) (le : P ≤ Q) (hh : Q infinity ≤ h) :
    ∀ᶠ k in atTop, IsSplitMono (B.moreWire le ≫ wireRead B Q h k) := by
  have := moreWire_split B le
  have := moreWire_split B (le_atHeight Q h)
  filter_upwards [expandS_split B (atHeight_inf hh)] with k hk
  unfold wireRead
  infer_instance

end Wire

section Sector

lemma sector_comp (B : Bead C) (h k) (φ ψ : LocallyConstant ArchSector ℤ) :
    B.paneSector h k φ ≫ B.paneSector h k ψ = B.paneSector h k (ψ * φ) := by
  have hm : B.tint (ψ * φ) = B.tint ψ * B.tint φ :=
    LocallyConstant.ext fun _ => Int.cast_mul ..
  rw [← B.skim_tint, ← B.skim_tint, ← B.skim_tint, hm,
    B.skim_mul (B.skims_tint_self _ _) (B.skims_tint_self _ _)]

/-- The sector action respects congruences: a pointwise-even LC label is
twice another LC label. -/
lemma sector_const_red (B : Bead C) (h k) (φ : LocallyConstant ArchSector ℤ) (z : ℤ)
    (hφ : ∀ δ, φ δ ≡ z [ZMOD 2]) :
    (red C.R 2).map (B.paneSector h k φ) = z • 𝟙 _ := by
  let c := LocallyConstant.const ArchSector z
  let w := (φ - c).map (· / 2)
  have hw : φ - c = (2:ℕ) • w := by
    apply LocallyConstant.ext
    intro δ
    have hd : (2:ℤ) ∣ φ δ - z := Int.modEq_iff_dvd.mp (hφ δ).symm
    change φ δ - z = (2:ℕ) • ((φ δ - z) / 2)
    simpa [nsmul_eq_mul] using (Int.mul_ediv_cancel' hd).symm
  have hc : (red C.R 2).map (B.paneSector h k c) = z • 𝟙 _ := by
    rw [paneSector_const, Functor.map_zsmul, CategoryTheory.Functor.map_id]
  rw [← hc, ← sub_eq_zero, ← Functor.map_sub, ← map_sub, hw, map_nsmul, Functor.map_nsmul]
  apply Proj.Hom.ext_matrix
  ext i j
  rw [two_smul, Proj.Hom.matrix_add, Matrix.add_apply, ← two_smul ℕ,
    nsmul_eq_mul, C.R.Wmod_end_char, zero_mul]
  rfl

/-- A row of the inverse sector matrices lifts to LC integer labels.
Apply to a coded vector to recover the chosen coordinate. -/
lemma uncode (V : Primary) (p : Nat.Primes) (k : ℕ) (j : V.obj.ι) :
    ∃ ψ : V.obj.ι → LocallyConstant ArchSector ℤ,
      ∀ w (φ : V.obj.ι → LocallyConstant ArchSector ℤ),
        (∀ i, V.Codes p k w i (φ i)) →
        ∀ δ, (∑ i, ψ i * φ i) δ ≡ w j [ZMOD (p.val ^ k : ℕ)] := by
  let A (δ : ArchSector) := V.stamp p k δ.gal⁻¹
  have hg : Continuous fun δ : ArchSector => δ.gal⁻¹ := continuous_subtype_val.inv
  have lift (i) : ∃ f : LocallyConstant ArchSector ℤ, ∀ δ, ↑(f δ) = A δ j i := by
    have lc : IsLocallyConstant fun δ => A δ j i :=
      (PadicInt.lc_toZModPow k).comp_continuous (((V.obj.continuous_act p).comp hg).matrix_elem j i)
    exact ⟨⟨_, lc.comp (fun x => (x.val : ℤ))⟩, fun δ => by simp⟩
  choose ψ hψ using lift
  refine ⟨ψ, fun w φ code δ => ?_⟩
  let M := V.stamp p k δ.gal
  have hφ : (fun i => (↑(φ i δ) : ZMod (p.val ^ k))) =
      M.mulVec (fun i => ↑(w i)) := by
    funext i
    simpa [Matrix.mulVec, dotProduct, M, zsmul_eq_mul, mul_comm] using (code i δ).symm
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  rw [LC.sum_apply]
  simp only [LocallyConstant.mul_apply, Int.cast_sum, Int.cast_mul, hψ]
  change (A δ).mulVec (fun i => ↑(φ i δ)) j = _
  rw [hφ, Matrix.mulVec_mulVec, show A δ * M = 1 from V.stamp_inv ..,
    Matrix.one_mulVec]

end Sector

lemma inscribed_projection (hk : 0 < k) (j : V.obj.ι) :
    let F := red C.R 2
    ∃ r : V.obj.ι → (F.obj (B.paneObj h k) ⟶ F.obj (B.paneObj h k)),
      ∀ (v : V.obj.ι → ℤ) {T : Raw C.R.A} {u : T ⟶ B.wireSec Q} {x},
        Inscribed B V Q h k (fun w => ∀ i, w i ≡ v i [ZMOD 2]) u x →
        ∑ i, F.map (x i) ≫ r i = v j • F.map (u ≫ wireRead B Q h k) := by
  intro F
  obtain ⟨ψ, hψ⟩ := uncode V dyad k j
  refine ⟨fun i => F.map (B.paneSector h k (ψ i)), ?_⟩
  intro v T u x hx
  induction hx with
  | single u w hw φ code =>
    have hg (δ) : (∑ i, ψ i * φ i) δ ≡ v j [ZMOD 2] := by
      refine Int.ModEq.trans ((hψ w φ code δ).of_dvd ?_) (hw j)
      exact_mod_cast (show dyad.val ∣ dyad.val ^ k from dvd_pow_self _ hk.ne')
    simp_rw [← F.map_comp, Category.assoc, sector_comp,
      ← Category.assoc u (wireRead ..), ← F.map_sum, ← Preadditive.comp_sum, ← map_sum]
    rw [F.map_comp, sector_const_red B h k _ _ hg, Preadditive.comp_zsmul, Category.comp_id]
  | sum _ ih =>
    simp only [F.map_sum, Preadditive.sum_comp]
    rw [Finset.sum_comm]
    simp_rw [ih, ← Finset.smul_sum]

lemma red_down {R : Realization} {T S : Raw R.A} {m n : ℕ} (d : m ∣ n)
    {f g : T ⟶ S} (h : (red R n).map f = (red R n).map g) :
    (red R m).map f = (red R m).map g := by
  apply Proj.Hom.ext_matrix
  funext i j
  have hn : R.reduce n (f.matrix i j) = R.reduce n (g.matrix i j) :=
    congrArg (fun a => a.matrix i j) h
  exact (R.red_reduce d _).symm.trans ((congrArg (R.red d) hn).trans (R.red_reduce d _))

/-- Marking keeps the scalar input multiplicity after decoding. We can
re-expand modulo two; the inverse sector action at coordinate j then
returns the scalar expansion of the j-th input. -/
public theorem marked_split (le : P ≤ Q) (hk : 0 < k)
    {x : V.obj.ι → V.obj.ι → (B.wireSec P ⟶ B.paneObj h k)}
    (hx : ∀ j, Marked B V le h k (Pi.single j 1) (x j))
    (hs : B.roofS ≤ Q) (hq : B.roof V ≤ Q) (hh : Q infinity ≤ h)
    (he : IsPageRead B V Q hq h k e) (hr : ∑ i, e i ≫ ℓ i = 𝟙 _)
    (ws : IsSplitMono (B.moreWire le ≫ wireRead B Q h k)) :
    TwoSplit (fun j => decode ℓ (x j)) := by
  let F := red C.R 2
  have recode (i l) :
      F.map (decode ℓ (x i)) ≫ F.map (e l) = F.map (x i l) := by
    rw [← F.map_comp]
    exact red_down (dvd_pow_self _ hk.ne') ((hx i).recorded.onCode hs hq hh he hr l)
  obtain ⟨⟨⟨s, hs⟩⟩⟩ := ws
  choose r hproj using fun j =>
    inscribed_projection (B := B) (Q := Q) (h := h) (V := V) hk j
  refine ⟨fun j => (∑ l, F.map (e l) ≫ r j l) ≫ F.map s, fun i j => ?_⟩
  change F.map (decode ℓ (x i)) ≫ ((∑ l, F.map (e l) ≫ r j l) ≫ F.map s) = _
  rw [← Category.assoc, Preadditive.comp_sum]
  simp_rw [← Category.assoc, recode]
  rw [hproj j _ (hx i), Preadditive.zsmul_comp, ← F.map_comp, hs, F.map_id]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, Pi.single_eq_same, one_smul]
  · rw [ite_eq_right hij, Pi.single_eq_of_ne (Ne.symm hij), zero_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
