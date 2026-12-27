module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Route


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Square

open P2 P4 Scenic

variable (q : Square)

/-- Initial port -/
def foyer (t : ℝ) : Port false where
  panel
    | false => ⟨q.b,q.p,t⟩
    | true => ⟨pinB q.a,0,q.a⟩
  a := q.a
  pad := pinA q.i₀

/-- D -/
def floor : Grade := ux (q.b.atDepth q.p) + uy (q.a • B)

/-- T -/
def plain (t : ℝ) : Halt false where
  d := q.floor + ux (q.r • A) + uy (q.j • B) - (lap q.P + lap q.Q)
  a := q.a
  time := t-q.p
  pad := pinA q.i₀

/-- Shared x panel of middle rectangle -/
def lintel : Panel where
  b := plus (plus q.b (pinA q.r)) q.U
  s := q.p
  t := q.p+q.h

def ledge (u : ℝ) : Port true where
  panel
    | false => q.lintel
    | true => ⟨q.bg,0,u⟩
  a := q.a
  pad := pinA q.i₁

def w : ℝ := q.a + q.γ

def outward (t u : ℝ) : Passage false false true where
  start := q.foyer t
  mid := q.plain t
  finish := q.ledge u
  penultimate := (q.plain t).d + lap q.P + ux q.U.pole - ux (q.ℓ • A) + uy (q.m • A)
  first := ⟨q.P+q.Q,q.w • A,0,pinA q.r,0,0⟩
  second := ⟨rev q.S,q.ℓ • A,0,pinA q.m,0,q.U⟩

abbrev quick := q.outward q.t q.u
abbrev full := q.outward q.t' q.u'

def steppe : Port true where
  panel
    | false => q.lintel
    | true => ⟨q.bg.bump q.γ,0,q.u'⟩
  a := q.a
  pad := pinA q.i₁

def threshold : Halt false where
  d := q.steppe.halt.d + ux q.V.pole + lap q.P + uy (q.k • B) -
    uy (q.m • A) + ux (q.n • A)
  a := q.a'
  time := q.z - q.p
  pad := pinA q.i₂

def portal : Port false where
  panel
    | false => ⟨q.bf,q.p,q.z⟩
    | true => ⟨pinB q.w,0,q.a⟩
  a := q.a'
  pad := pinA q.i₂

def inward : Passage true false false where
  start := q.steppe
  mid := q.threshold
  finish := q.portal
  penultimate := q.portal.halt.d
  first := ⟨q.S,q.m • A,0,pinA q.n,0,q.V⟩
  second := ⟨q.P,q.w • A,(q.j+q.k) • B,pinA q.e,0,0⟩

def liftFee : Grade := uy (q.γ • B)

lemma foyer_d (t) : (q.foyer t).halt.d = q.floor := by
  rw [xy]
  simp [foyer,Panel.pole,floor,Backdrop.atDepth]

lemma steppe_d (u) : q.steppe.halt.d = (q.ledge u).halt.d + q.liftFee := by
  rw [xy,xy]
  simp [steppe,ledge,liftFee,Panel.pole,Backdrop.atDepth,Backdrop.bump,Backdrop.pin_pole,
    B,uy,add_assoc]

lemma steppe_padded :
    q.inward.start.halt.padded = q.full.finish.halt.padded + q.liftFee := by
  change q.steppe.halt.d + q.steppe.halt.extra = _
  rw [steppe_d q q.u',add_right_comm]
  rfl

lemma echo₁ :
    q.inward.first.stamp = q.full.second.stamp :=
  (Twist.pair_rev ..).symm

lemma echo₂ :
    q.inward.second.stamp = q.full.first.stamp :=
  rfl

namespace Proper

variable {T : Primary} {q : Square} (h : Proper T q)
include h

lemma j_nn : 0 ≤ q.j := h.j ▸ add_nonneg (add_nonneg h.γ_nn (nuNN h.P_nn)) (nuNN h.Q_nn)

lemma h_nn : 0 ≤ q.h :=
  h.h ▸ add_nonneg (add_nonneg h.a_pos.le h.r_nn) (map_nonneg P2.mass h.outpay.nonneg)

lemma w_nn : 0 ≤ q.w := add_nonneg h.a_pos.le h.γ_nn

lemma ledge_d (u) :
    (q.ledge u).halt.d = q.floor + ux (q.r • A) + uy (q.j • B) + ux q.U.pole + uy (q.m • A) := by
  rw [xy]
  simp [ledge,lintel,Panel.pole,Backdrop.atDepth,h.bg,floor,ux,uy]
  abel

lemma portal_d :
    q.portal.halt.d = q.floor + ux (q.r • A) + ux q.U.pole + ux q.V.pole +
      ux (q.n • A) + ux (q.e • A) + q.liftFee := by
  rw [xy]
  simp [portal,Panel.pole,Backdrop.atDepth,h.bf,floor,ux,uy,w,add_smul,liftFee]
  abel

lemma threshold_d : q.threshold.d = q.floor + ux (q.r • A) + ux q.U.pole +
    ux q.V.pole + q.liftFee + lap q.P + uy (q.j • B) + uy (q.k • B) + ux (q.n • A) := by
  rw [threshold]
  dsimp only
  rw [steppe_d q 0, h.ledge_d]
  abel

lemma lintel_mass : q.lintel.t = q.lintel.b.mass := by
  simp [lintel,Backdrop.mass,h.h,Aw]
  have z := h.width
  unfold Backdrop.mass at z
  linarith

lemma foyer_good {t} (ht : q.p ≤ t) (ht' : t ≤ q.t') : (q.foyer t).Good := by
  refine ⟨h.a_pos,?_,?_,?_,?_⟩
  · simpa [foyer] using An h.i₀_nn
  · rintro (_|_)
    · exact ht
    · exact h.a_pos.le
  · change t ≤ q.b.mass + (pinA _).mass
    have g : (pinA q.i₀).mass = q.i₀ := by simp [Backdrop.mass,Aw]
    rw [g]
    linarith [h.wide_in,h.width]
  · simp [foyer,Backdrop.mass,Bw]

lemma ledge_good {u} (hu : 0 ≤ u) (hu' : u ≤ q.u') : (q.ledge u).Good := by
  refine ⟨h.a_pos,?_,?_,?_,h.lintel_mass.le⟩
  · simpa [ledge] using An h.i₁_nn
  · rintro (_|_)
    · exact le_add_of_nonneg_right h.h_nn
    · exact hu
  · simpa [ledge,Backdrop.mass,Aw] using hu'.trans h.wide_out

lemma steppe_good : q.steppe.Good := by
  have g := h.ledge_good (h.u_nn.trans h.longer) le_rfl
  refine ⟨g.pos,g.pad_nn,?_,g.active.trans (add_le_add_left ?_ _),g.spectator⟩
  · rintro (_|_)
    · exact g.ordered false
    · exact g.ordered true
  · simpa [steppe,ledge,Backdrop.mass,Backdrop.bump,Backdrop.pin_pole] using h.γ_nn

lemma portal_good : q.portal.Good := by
  refine ⟨h.a'_pos,?_,?_,?_,?_⟩
  · simpa [portal] using An h.i₂_nn
  · rintro (_|_)
    · exact h.left.trans h.short
    · exact h.a_pos.le
  · have g : q.z ≤ q.bf.mass + q.i₂ := by linarith [h.wide_end]
    simpa [portal,Backdrop.mass,Aw] using g
  · simpa [portal,Backdrop.mass,Bw,w] using h.γ_nn

lemma first_good (t u) :
    (q.outward t u).first.Good T (q.foyer t).halt (q.plain t) where
  seam_nn := add_nonneg h.P_nn h.Q_nn
  pin_nn := An h.w_nn
  cash_nn := by simpa [outward] using An h.r_nn
  loss_nn := le_rfl
  fare_nn := pole_zero.ge
  funded := by
    rw [foyer_d]
    simp [Bill.ticket,Bill.charge,Bill.feePole,Bill.lossPole,Bill.report,Bill.den,Bill.seamCut,
      outward,pole_zero,plain,lap]
    exact Twist.unary_nonneg _ (Bn h.j_nn)
  guard := by
    simpa [outward,w,Bill.feePole,Bill.lossPole] using h.guardA
  critical := by
    simp [Bill.stamp,Bill.pinCut,outward,plain,floor,w,ux,uy,lap,
      Twist.width_pair (by decide : false ≠ true),Aw,Bw,Seam.mass_rev]
    linarith [h.j]
  null := by
    have z : q.P + q.Q ∈ nulls Seam := by
      rw [show q.P + q.Q = q.P-q.S + (q.Q+q.S) by abel]
      exact (nulls Seam).add_mem h.Ps h.Qs
    simpa [Bill.stamp,Bill.pinCut,outward,plain,floor,ux,uy,lap,
      SeamTuple.pair_apply] using (nulls Seam).neg_mem z
  straight _ := ⟨rfl,(add_zero _).le,rfl,le_rfl,Apart.symm (Apart.zero_left _)⟩
  switch e := (e rfl).elim

lemma lit_rev : Lit (rev q.S) := by
  intro t ht
  rw [Seam.rev_eq,Seam.toProfile_transpose,Profile.transpose_apply] at ht
  have he := h.lit _ (pos_of_mul_pos_right ht (inv_nonneg.mpr (Real.exp_nonneg _)))
  change Common.gaussChar t.g⁻¹ = _ at he
  simpa using he

lemma second_good {t u} (guard : costPin (rev q.S) (u • Pole.H) ((t-q.p) • Pole.H)) :
    (q.outward t u).second.Good T (q.plain t) (q.outward t u).pen where
  seam_nn := map_nonneg _ h.S_nn
  pin_nn := An h.ℓ_nn
  cash_nn := by simpa [outward] using An h.m_nn
  loss_nn := le_rfl
  fare_nn := h.outpay.nonneg
  funded := by
    simp [Bill.ticket,Bill.charge,Bill.feePole,Bill.lossPole,Bill.report,Bill.den,Bill.pinCut,
      outward,Passage.pen,ux,uy]
    convert le_add_of_nonneg_right (show 0 ≤ lap q.P from Twist.pair_nonneg _ _ h.P_nn) using 1
    dsimp [lap]
    abel
  guard := by simpa [outward,Bill.feePole,Bill.lossPole] using h.guardBo
  critical := by
    simp [Bill.stamp,Bill.seamCut,outward,Passage.pen,plain,floor,ux,uy,lap,Twist.pair_rev,
      Twist.width_pair (by decide : false ≠ true),Aw,Seam.mass_eq]
    have z := h.width
    have t := h.ℓ
    dsimp [Backdrop.mass] at *
    linarith
  null := by
    simp [Bill.stamp,Bill.seamCut,outward,Passage.pen,plain,floor,ux,uy,lap,
      Twist.pair_rev]
    convert (nulls Seam).neg_mem (show q.Q+q.S ∈ nulls Seam from h.Qs) using 1
    abel
  straight e := by cases e
  switch _ := by
    refine ⟨h.lit_rev,h.out,h.outpay,?_,?_⟩
    · simpa [Passage.pen,outward,plain,ledge,Port.halt,Bill.feePole,Bill.lossPole,add_smul]
        using h.guardBi
    · simpa [Passage.pen,outward,plain,ledge,Port.halt,Halt.guardPole,Bill.longPole,Bill.lossPole]
        using guard

lemma outward_good {t u} (ht : q.p ≤ t) (ht' : t ≤ q.t') (hu : 0 ≤ u) (hu' : u ≤ q.u')
    (guard : costPin (rev q.S) (u • Pole.H) ((t-q.p) • Pole.H)) :
    (q.outward t u).Good T where
  start := h.foyer_good ht ht'
  entire := by simp [Port.Entire,outward,foyer,Backdrop.mass,Bw]
  mid := by
    refine ⟨?_,h.a_pos,sub_nonneg.mpr ht⟩
    simpa [outward,plain] using An h.i₀_nn
  finish := h.ledge_good hu hu'
  first := h.first_good t u
  second := h.second_good guard
  tail := by
    simp only [outward,plain,h.ledge_d]
    have pay : 0 ≤ lap q.Q + ux (q.ℓ • A) :=
      add_nonneg (Twist.pair_nonneg _ _ h.Q_nn) (Twist.unary_nonneg _ (An h.ℓ_nn))
    convert le_add_of_nonneg_right pay using 1
    abel

lemma quick_good : q.quick.Good T :=
  h.outward_good h.left (h.short.trans h.long) h.u_nn h.longer h.short_guard

lemma full_good : q.full.Good T :=
  h.outward_good (h.left.trans (h.short.trans h.long)) le_rfl (h.u_nn.trans h.longer) le_rfl
    h.long_guard

lemma third_good :
    q.inward.first.Good T q.steppe.halt q.threshold where
  seam_nn := h.S_nn
  pin_nn := An h.m_nn
  cash_nn := by simpa [inward] using An h.n_nn
  loss_nn := le_rfl
  fare_nn := h.bpay.nonneg
  funded := by
    simp [Bill.ticket,Bill.charge,Bill.feePole,Bill.lossPole,Bill.report,Bill.den,Bill.pinCut,
      inward,threshold,ux,uy]
    have pay : 0 ≤ lap q.P + uy (q.k • B) :=
      add_nonneg (Twist.pair_nonneg _ _ h.P_nn) (Twist.unary_nonneg _ (Bn h.k_nn))
    convert le_add_of_nonneg_right pay using 1
    dsimp [uy]
    abel
  guard := by simpa [inward,Bill.feePole,Bill.lossPole] using h.guardCo
  critical := by
    rw [h.threshold_d]
    simp [Bill.stamp,Bill.seamCut,inward,floor,ux,uy,lap,liftFee,
      Twist.width_pair (by decide : false ≠ true),Bw,Seam.mass_rev]
    linarith [h.k]
  null := by
    rw [h.threshold_d]
    simpa [Bill.stamp,Bill.seamCut,inward,floor,ux,uy,lap,liftFee,SeamTuple.pair_apply]
      using (show q.P-q.S ∈ nulls Seam from h.Ps)
  straight e := by cases e
  switch _ := by
    refine ⟨h.lit,h.bck,h.bpay,?_,?_⟩
    · simpa [inward,threshold,steppe,Port.halt,Bill.feePole,Bill.lossPole,add_smul] using h.guardCi
    · simpa [inward,threshold,steppe,Port.halt,Halt.guardPole,Bill.longPole,Bill.lossPole]
        using h.return_guard

lemma fourth_good :
    q.inward.second.Good T q.threshold q.portal.halt where
  seam_nn := h.P_nn
  pin_nn := An h.w_nn
  cash_nn := by simpa [inward] using An h.e_nn
  loss_nn := le_rfl
  fare_nn := pole_zero.ge
  funded := by
    rw [h.threshold_d,Bill.report,h.portal_d]
    simp [Bill.ticket,Bill.charge,Bill.feePole,Bill.lossPole,Bill.den,Bill.seamCut,
      inward,pole_zero,ux,uy,lap,add_smul]
    exact le_of_eq (by abel)
  guard := by simpa [inward,Bill.feePole,Bill.lossPole,w] using h.guardD
  critical := by
    rw [xy]
    simp [Bill.stamp,Bill.pinCut,inward,ux,uy,portal,Panel.pole,Backdrop.mass,
      Aw,Bw]
  null := by rw [xy]; simp [Bill.stamp,Bill.pinCut,ux,uy]
  straight _ := by
    refine ⟨rfl,(add_zero _).le,rfl,Bn (add_nonneg h.j_nn h.k_nn),apart_pins ?_ _ _⟩
    simp
    intro e; have : (3 : ℕ) = 2 := congrArg Subtype.val e; contradiction
  switch e := (e rfl).elim

lemma inward_good : q.inward.Good T where
  start := h.steppe_good
  entire := h.lintel_mass
  mid := by
    refine ⟨?_,h.a'_pos,sub_nonneg.mpr (h.left.trans h.short)⟩
    simpa [inward,threshold] using An h.i₂_nn
  finish := h.portal_good
  first := h.third_good
  second := h.fourth_good
  tail := le_rfl

private lemma bridge :
    0 ≤ ux q.V.pole + lap q.P + uy (q.k • B) + ux (q.n • A) :=
  add_nonneg (add_nonneg
    (add_nonneg (Twist.unary_nonneg _ h.bpay.nonneg) (Twist.pair_nonneg _ _ h.P_nn))
    (Twist.unary_nonneg _ (Bn h.k_nn))) (Twist.unary_nonneg _ (An h.n_nn))

private lemma extra :
    q.full.mid.extra ≤ q.inward.mid.extra := by
  change ux (pinA q.i₀).pole ≤ ux (pinA q.i₂).pole
  rw [pinA_pole,pinA_pole]
  exact (Twist.unaryHom false).monotone'
    (smul_le_smul_of_nonneg_right h.pad_step (Pole.atBase_nonneg _))

lemma gain_mid :
    q.full.mid.padded + q.liftFee ≤ q.inward.mid.padded := by
  rw [Halt.padded, Halt.padded, add_right_comm]
  refine add_le_add ?_ h.extra
  simp only [full,outward,plain,inward,h.threshold_d]
  have fee : 0 ≤ ux q.U.pole + (lap q.P + lap q.Q) :=
    add_nonneg (Twist.unary_nonneg _ h.outpay.nonneg) (add_nonneg
      (Twist.pair_nonneg _ _ h.P_nn) (Twist.pair_nonneg _ _ h.Q_nn))
  convert le_add_of_nonneg_right (add_nonneg h.bridge fee) using 1
  abel

lemma gain_end :
    q.full.start.halt.padded + q.liftFee ≤ q.inward.pen.padded := by
  rw [Halt.padded,Halt.padded,add_right_comm]
  refine add_le_add ?_ h.extra
  simp only [full,outward,Passage.pen,inward,foyer_d,h.portal_d]
  gcongr
  exact le_trans (le_trans (le_trans (le_trans
    (le_add_of_nonneg_right (Twist.unary_nonneg _ (An h.r_nn)))
    (le_add_of_nonneg_right (Twist.unary_nonneg _ h.outpay.nonneg)))
    (le_add_of_nonneg_right (Twist.unary_nonneg _ h.bpay.nonneg)))
    (le_add_of_nonneg_right (Twist.unary_nonneg _ (An h.n_nn))))
    (le_add_of_nonneg_right (Twist.unary_nonneg _ (An h.e_nn)))

omit h in
private lemma tallyForm {i j : Bool} (f : Bill i j) (p : Halt i) (q : Halt j) :
    f.tally p q = (q.d + f.den) + (q.extra + p.extra) := by
  unfold Bill.tally Halt.padded
  abel

lemma gain₁ :
    q.full.second.tally q.full.mid q.full.pen + q.liftFee ≤
      q.inward.first.tally q.inward.start.halt q.inward.mid := by
  rw [tallyForm,tallyForm,add_right_comm]
  refine add_le_add ?_ ?_
  · simp [Passage.pen,full,outward,plain,inward,h.threshold_d,Bill.den,Bill.pinCut]
    have fee : 0 ≤ lap q.Q := Twist.pair_nonneg _ _ h.Q_nn
    convert le_add_of_nonneg_right (add_nonneg h.bridge fee) using 1
    dsimp [ux,uy]
    abel
  · rw [add_comm]; exact add_le_add_left h.extra _

lemma gain₂ :
    q.full.first.tally q.full.start.halt q.full.mid + q.liftFee ≤
      q.inward.second.tally q.inward.mid q.inward.pen := by
  rw [tallyForm,tallyForm,add_right_comm]
  refine add_le_add ?_ (add_le_add h.extra h.extra)
  simp [full,outward,plain,Passage.pen,inward,h.portal_d,Bill.den,Bill.seamCut,
    lap,add_smul]
  have fee : 0 ≤ ux q.U.pole + ux (q.e • A) :=
    add_nonneg (Twist.unary_nonneg _ h.outpay.nonneg) (Twist.unary_nonneg _ (An h.e_nn))
  convert le_add_of_nonneg_right (add_nonneg h.bridge fee) using 1
  dsimp [uy,lap]
  abel

end Proper

namespace Moves
variable {I : Type} {v : I → ℝ}

private lemma aPole {s} (h : Controlled v s) :
    Controlled v (fun i => (pinA (s i)).pole) := by
  simp only [pinA_pole]; exact .smul (.const ..) h

private lemma bPole {s} (h : Controlled v s) :
    Controlled v (fun i => (pinB (s i)).pole) := by
  simp only [pinB_pole]; exact .smul (.const ..) h

variable {q : I → Square} (m : Moves v q)
include m

lemma lintel : Panel.Cheap v (fun i => (q i).lintel) where
  b := by
    simp only [Square.lintel,plus_pole]
    exact (m.b.add (aPole m.r)).add m.U
  s := m.p
  t := m.p.add m.h

lemma w : Controlled v (fun i => (q i).w) := m.a.add m.γ

lemma outward {t u} (ht : Controlled v t) (hu : Controlled v u) :
    Passage.Cheap v (fun i => (q i).outward (t i) (u i)) := by
  have x : Port.Cheap v (fun i => (q i).foyer (t i)) := by
    refine ⟨?_,aPole m.i₀⟩
    rintro (_|_)
    · exact ⟨m.b,m.p,ht⟩
    · exact ⟨bPole m.a,.const ..,m.a⟩
  have y : Calm v (fun i => ((q i).plain (t i)).d) := by
    have z : Calm v (fun i => (q i).floor) := by simpa only [foyer_d] using x.halt.d
    exact ((z.add (.unary _ (.smul (.const ..) m.r))).add (.unary _ (.smul (.const ..) m.j))).sub
      (.add (.pair _ _ m.P) (.pair _ _ m.Q))
  refine ⟨x,⟨y,aPole m.i₀⟩,⟨?_,aPole m.i₁⟩,?_,?_,?_⟩
  · rintro (_|_)
    · exact m.lintel
    · exact ⟨m.bg,.const ..,hu⟩
  · exact (((y.add (.pair _ _ m.P)).add (.unary _ m.U)).sub
      (.unary _ (.smul (.const ..) m.ℓ))).add (.unary _ (.smul (.const ..) m.m))
  · exact ⟨m.P.add m.Q,.smul (.const ..) m.w,.const ..,aPole m.r,.const ..⟩
  · exact ⟨m.S.rev,.smul (.const ..) m.ℓ,.const ..,aPole m.m,.const ..⟩

lemma inward :
    Passage.Cheap v (fun i => (q i).inward) := by
  have x : Port.Cheap v (fun i => (q i).steppe) := by
    refine ⟨?_,aPole m.i₁⟩
    rintro (_|_)
    · exact m.lintel
    · refine ⟨?_,.const ..,m.u'⟩
      simp only [steppe,Backdrop.bump,Backdrop.pin_pole]
      exact m.bg.add (.smul (.const ..) m.γ)
  have z : Port.Cheap v (fun i => (q i).portal) := by
    refine ⟨?_,aPole m.i₂⟩
    rintro (_|_)
    · exact ⟨m.bf,m.p,m.z⟩
    · exact ⟨bPole m.w,.const ..,m.a⟩
  refine ⟨x,⟨?_,aPole m.i₂⟩,z,z.halt.d,?_,?_⟩
  · exact ((((x.halt.d.add (.unary _ m.V)).add (.pair _ _ m.P)).add
      (.unary _ (.smul (.const ..) m.k))).sub (.unary _ (.smul (.const ..) m.m))).add
      (.unary _ (.smul (.const ..) m.n))
  · exact ⟨m.S,.smul (.const ..) m.m,.const ..,aPole m.n,.const ..⟩
  · exact ⟨m.P,.smul (.const ..) m.w,.smul (.const ..) (m.j.add m.k),aPole m.e,.const ..⟩

end Moves

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Square
