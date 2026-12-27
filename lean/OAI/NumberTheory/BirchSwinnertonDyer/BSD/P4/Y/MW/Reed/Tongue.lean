module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed.Vibrato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilBG.Construction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed

open BSD.Common BSD.P2 PowerSeries
open LineBundle

private def eps : Qbar⟦X⟧ →+* DualNumber Qbar where
  toFun f := ⟨f.constantCoeff, coeff 1 f⟩
  map_one' := by ext <;> simp [coeff_one]
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [coeff_one_mul,mul_comm,add_comm]

private lemma eps_base : eps.comp C = algebraMap Qbar _ := by
  apply RingHom.ext; intro x
  ext <;> simp [eps]

variable {G : GS Qbar} {U : G.space.OpenSub}
    {α : G.pt (C : Qbar →+* Qbar⟦X⟧)}

lemma Pitch.coeff_one_double (w : Pitch U) (hc : G.space.center α = (0 : G.pts Qbar))
    (h : U.contains α) (h' : U.contains (2 • α : G.pt C)) :
    coeff 1 (w.val _ h') = 2 * coeff 1 (w.val _ h) := by
  let x := G.map eps eps_base α
  let d : G.Lie := ⟨x, by unfold x; rw [G.map_map]; exact hc⟩
  let y := G.map eps eps_base (2 • α : G.pt C)
  have hx : U.contains x := U.contains_map h eps eps_base
  have hy : U.contains y := U.contains_map h' eps eps_base
  have e : G.map _ (DualNum.scale_comp_algebraMap 2) x = y := by
    unfold y
    rw [map_nsmul]
    exact_mod_cast GS.Lie.nat_scale 2 d
  have a := w.transfer hx hy _ _ e
  rw [← w.transfer h hx eps eps_base rfl,
      ← w.transfer h' hy eps eps_base rfl] at a
  exact congrArg TrivSqZeroExt.snd a.symm

lemma center_double (hc : G.space.center α = (0 : G.pts Qbar)) :
    G.space.center (2 • α : G.pt C) = (0 : G.pts Qbar) := by
  let c := G.map (f := (C : Qbar →+* Qbar⟦X⟧)) (g := algebraMap Qbar Qbar) constantCoeff
    (show constantCoeff.comp C = algebraMap Qbar Qbar from RingHom.ext fun _ => constantCoeff_C _)
  change c (2 • α) = 0
  rw [map_nsmul, show c α = 0 from hc, smul_zero]

lemma Pitch.coeff_double [G.space.IsCurve]
    (p : G.space.Param (0 : G.pts Qbar)) (hp : p.arc = α) (r w : Pitch U)
    (h : U.contains α) (h' : U.contains (2 • α : G.pt C))
    (hr : r.val _ h = X ^ 2)
    (hw0 : constantCoeff (w.val _ h) = 0) (hw : coeff 1 (w.val _ h) ≠ 0) :
    (∀ i < 2, coeff i (r.val _ h') = 0) ∧ coeff 2 (r.val _ h') = 4 := by
  have hc : G.space.center α = (0 : G.pts Qbar) := hp ▸ p.center
  have := Sch.smooth_dim_curve G.space
  obtain ⟨a,ha,he⟩ := (p.solve (2 • α : G.pt C) (center_double hc)).exists
  rw [hp] at he
  have cv (s : Pitch U) : s.val _ h' = Sch.changeVar ha (s.val _ h) :=
    (s.transfer h h' (Sch.changeVar ha).toRingHom
      (RingHom.ext (Sch.changeVar ha).commutes) he).symm
  have xx : Sch.changeVar ha X = a := substAlgHom_X _
  have ac : a.constantCoeff = 0 :=
    congrArg constantCoeff xx.symm |>.trans
      ((Sch.constantCoeff_changeVar _ _).trans constantCoeff_X)
  have lin : coeff 1 a = 2 := by
    obtain ⟨z, hz⟩ := X_dvd_iff.mpr hw0
    apply mul_right_cancel₀ hw
    rw [← w.coeff_one_double hc h h', cv, hz,map_mul (Sch.changeVar ha),xx]
    rw [coeff_one_mul, coeff_one_mul, Sch.constantCoeff_changeVar, ac]
    simp
  rw [cv,hr,map_pow,xx]
  obtain ⟨z,hz⟩ := X_dvd_iff.mpr ac
  have zl : z.constantCoeff = 2 := by simpa [hz] using lin
  rw [hz,mul_pow]
  constructor
  · intro i hi
    rw [coeff_X_pow_mul', _root_.ite_eq_right hi.not_ge]
  · rw [coeff_X_pow_mul', _root_.ite_eq_left le_rfl]
    simp [zl]
    norm_num

lemma radical {Y : Sch Qbar} [Y.IsCurve] {M : LineBundle Y}
    {θ σ : M.Section} (deg : 0 < M.degree)
    (gen : ∀ x : Y.pts Qbar, θ.app x ≠ 0 ∨ σ.app x ≠ 0)
    (x : Y.pts Qbar) (ord : θ.order x = 2) :
    ∃ (p : Y.Param x) (e : (M.fiber p.arc).Frame),
      e.coord (θ.app p.arc) = X ^ 2 ∧ e.coord (σ.app p.arc) = 1 := by
  have pair : PencilBG.Pair (X := ⟨Y,inferInstance⟩) θ σ := ⟨deg, gen⟩
  have hx : θ.app x = 0 := Section.one_le_order_iff.mp (by rw [ord]; decide)
  have t : PencilBG.test (X := ⟨Y,inferInstance⟩) θ σ (some 0) = θ := by simp [PencilBG.test]
  have lab : pair.label x = some 0 := (pair.label_iff ..).mpr (by rw [t]; exact hx)
  obtain ⟨D,_⟩ := PencilBG.charts pair pair.points.some
  have ind : D.index x = 2 := by
    have := D.order x
    rw [lab,t,ord] at this
    exact_mod_cast this.symm
  refine ⟨D.a x,D.e x,?_,?_⟩
  · change M.taylor _ _ θ = _
    rw [D.x_eq,ind,lab]
    simp [PencilBG.xval]
  · change M.taylor _ _ σ = _
    rw [D.y_eq,lab]
    rfl

/-- Filling the disk: two points over each small nonzero coordinate,
hence *all* points with small coordinate belong to the disk. -/
lemma fill {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
    {Y : Sch K} [Y.IsCurve] {M : LineBundle Y} {θ σ : M.Section}
    (deg : M.degree = 2) {r : ℝ} (hr : 0 < r)
    (disk : (x : K) → ‖x‖ < r → Y.pts K)
    (inj : ∀ x hx y hy, disk x hx = disk y hy → x = y)
    (span : σ.app (disk 0 (by rwa [norm_zero])) ≠ 0)
    (center : ∀ y : Y.pts K, θ.app y = 0 → disk 0 (by rwa [norm_zero]) = y)
    (square : ∀ x hx, θ.app (disk x hx) = x^2 • σ.app (disk x hx))
    {z : K} (hz : ‖z‖ < r^2) (p : Y.pts K) (hp : θ.app p = z • σ.app p) :
    ∃ x hx, x^2 = z ∧ disk x hx = p := by
  by_cases h : z = 0
  · subst z
    rw [zero_smul] at hp
    exact ⟨0, _, by simp, center _ hp⟩
  let s := θ - z • σ
  have zero (y : Y.pts K) : s.app y = 0 ↔ θ.app y = z • σ.app y := by
    simp [s, sub_eq_zero]
  have ne : s ≠ 0 := by
    intro he
    have hzero := (zero (disk 0 (by rwa [norm_zero]))).mp (by simp [he])
    rw [square, zero_pow (by decide),zero_smul] at hzero
    exact (smul_ne_zero h span) hzero.symm
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  let b (u : Bool) := if u then x else -x
  have bs (u) : b u ^ 2 = z := by cases u <;> simp [b,hx]
  have br (u) : ‖b u‖ < r :=
    lt_of_pow_lt_pow_left₀ 2 hr.le (by rwa [← norm_pow,bs])
  have bn : -x ≠ x := neg_ne_self.mpr (by intro e; apply h; rw [← hx,e]; simp)
  have bi : Function.Injective b := by
    intro u v
    cases u <;> cases v
    · intro; rfl
    · exact fun e => (bn e).elim
    · exact fun e => (bn e.symm).elim
    · intro; rfl
  have real : s.Realizes (fun u => disk _ (br u)) (fun _ => 1) := by
    refine Section.realizes_of_le ne (fun _ _ e => bi (inj _ _ _ _ e)) (by simp [deg]) ?_
    intro u
    rw [Nat.cast_one, Section.one_le_order_iff, zero, square, bs]
  obtain ⟨u,hu⟩ := real.all p ((zero p).mpr hp)
  exact ⟨b u, br u, bs u, hu⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed
