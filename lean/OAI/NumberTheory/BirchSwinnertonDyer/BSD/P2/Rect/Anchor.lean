module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Move


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type} [Finite I]

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable [Length C] [Length.Complete C]
variable {V : Net (I → Pole) C} {o : I → ℝ} {c : ℝ}
variable {B D E : I → Pole} {i j : I} {P Q : Pole} {q : Seam}
variable {τ : ℝ} {r : Rig τ}

def oneAx (i : I) (A : Pole) : I → Pole := put i 0 A

omit [Finite I] in
@[simp] theorem oneAx_self [Finite I] (i : I) (A) : oneAx i A i = A := put_self ..

omit [Finite I] in
@[simp] theorem oneAx_ne [Finite I] {i j : I} (h : i ≠ j) (A) : oneAx j A i = 0 := by simp [oneAx,h]

@[simp] theorem oneAx_zero (i : I) : oneAx i 0 = 0 := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem oneAx_nn (i : I) (hp : 0 ≤ P) : 0 ≤ oneAx i P := by
  intro j
  by_cases h : j = i <;> simp [h,hp]

theorem oneAx_sub (i : I) (P Q) : oneAx i (P-Q) = oneAx i P - oneAx i Q := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem lower_ax (B : I → Pole) (i P) : lower B i P = B - oneAx i P := by
  funext j
  by_cases h : j = i <;> simp [h]

omit [Finite I] in
theorem wd_add [Finite I] (o : I → ℝ) (B D : I → Pole) (i) :
    wd o (B + D) i = wd o B i + mass (D i) :=
  width_add ..

namespace Rig
variable {x z : I}

structure Clear (r : Rig τ) (A : Pole) : Prop where
  off (i : ℕ) : Off A (r.Z i).pole

lemma Clear.ex {A} (h : r.Clear A) (i : ℕ) : Off A (r.X i).pole :=
  (h.off i).mono_right (r.X i).nonneg (r.le i)

lemma Clear.zero (r : Rig τ) : r.Clear 0 :=
  ⟨fun i => by simp [Off,(r.Z i).nonneg]⟩

lemma clear_pull (m : BoxLaw o V) (h : x ≠ z) (g : B ≤ D)
    (ox : r.Clear (D x - B x)) (oz : r.Clear (D z - B z)) :
    pull (V.go g) (r.fog V x z D) = r.fog V x z B :=
  r.fog_pull m h g ox.ex oz.off

lemma x_detect (r : Rig τ) (m : BoxLaw o V) (x : I) {U : Subobject (V.obj B)}
    (le : ∀ k, U ≤ cut V B x (r.X k).nonneg) : U = ⊥ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (wd o B x / (r.X 0).pole.width)
  rw [div_lt_iff₀ (r.X 0).width_pos] at hn
  refine m.detect (f := fun k : Fin n => (r.X k).pole)
    (fun k => (r.X k).nonneg) (fun _ _ e => r.off (Fin.val_injective.ne e)) ?_
    (fun k => le k)
  rw [map_sum]
  have e (k : Fin n) : mass (r.X k).pole = (r.X 0).pole.width := r.equal _ _
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact hn.le

lemma fog_bot (r : Rig τ) (m : BoxLaw o V) (x : I) (w : wd o B z ≤ r.m) :
    r.fog V x z B = ⊥ := by
  refine r.x_detect m x (fun k => (r.fog_le V B x z k).trans ?_)
  rw [query,m.cut_bot _ (w.trans (r.wid k).ge),sup_bot_eq]

lemma disjoint_leg (m : BoxLaw o V) (h : x ≠ z) (B) (g : D ≤ E) (t)
    (ox : r.Clear (E x - D x)) (oz : r.Clear (E z - D z))
    (d : Disjoint (seamKernel V (B+D) t) (r.fog V x z (B+D))) :
    Disjoint (leg V B g t) (r.fog V x z (B+E)) := by
  apply leg_disjoint
  rw [clear_pull m h (preLE B g) (by simpa) (by simpa)]
  exact d

end Rig

lemma leg_vessel (m : BoxLaw o V) (B) (g : D ≤ E) (h : i ≠ j)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (e : D = E - oneAx i P - oneAx j Q) :
    leg V B g 0 = vessel V (B+E) i j hp hq := by
  rw [leg_zero,m.vessel_image _ h]
  apply image_go_eq V
  rw [lower_ax,lower_ax,e]
  abel

/-- Region for comparing translations. -/
def Strip (o : I → ℝ) (x z : I) (a m : ℝ) (B : I → Pole) : Prop :=
  a + 1 ≤ wd o B x ∧ wd o B z = m

namespace Rig

variable {x z : I} {A : Pole}

lemma anchor (l : Loaded o c V) (h : x ≠ z) (mA : r.Mobile A) (mP : r.Mobile P)
    (oA : r.Clear A) (oP : r.Clear P) (e : mass P = mass A) :
    NearRanks o c (Strip o x z (mass A) r.m) (40*τ)
      (imprint V 0 (oneAx x (A-P))) (imprint V 0 (oneAx z (A-P))) := by
  let T := oneAx x A + oneAx z A
  have ht := r.pos
  have ha := map_nonneg mass mA.nonneg
  have w (j i : I) : mass (oneAx j (A-P) i) = (0:ℝ) := by
    by_cases ij : i = j
    · rw [ij,oneAx_self,map_sub,e,sub_self]
    · simp [ij]
  have lx : oneAx x (A-P) ≤ T := by
    rw [oneAx_sub]
    exact (sub_le_self _ (oneAx_nn _ mP.nonneg)).trans
      (le_add_of_nonneg_right (oneAx_nn _ mA.nonneg))
  have lz : oneAx z (A-P) ≤ T := by
    rw [oneAx_sub]
    exact (sub_le_self _ (oneAx_nn _ mP.nonneg)).trans
      (le_add_of_nonneg_left (oneAx_nn _ mA.nonneg))
  refine nearRanks_of_close l.toMeasured (by positivity)
    (.zero l.toMeasured (w x)) (.zero l.toMeasured (w z)) lx lz
    (fun g => r.fog_go V x z g) ?_
  rintro B ⟨wx,wz⟩
  have bot (j) : r.fog V x z (B+oneAx j (A-P)) = ⊥ :=
    r.fog_bot l.box x (by rw [wd_add,w,wz,add_zero])
  constructor
  · apply disjoint_leg l.box h
    · simpa [T,h]
    · simpa [T,h.symm]
    · simp [bot]
  · apply disjoint_leg l.box h
    · simpa [T,h]
    · simpa [T,h.symm]
    · simp [bot]
  · rw [leg_vessel l.box B lx h mP.nonneg mA.nonneg
        (by rw [oneAx_sub]; unfold T; abel),
      leg_vessel l.box B lz h mA.nonneg mP.nonneg
        (by rw [oneAx_sub]; unfold T; abel),
      sup_comm]
    refine (exchange l h mA mP wx (by linarith) e.le
      (by simp [wd_add,T,h]) (by simp [wd_add,T,h.symm,wz])).trans ?_
    have same : coeff o c (B+T) x z = coeff o c B x z :=
      coeff_congr fun k hk hk' => by simp [wd_add,T,hk,hk']
    rw [same,vol_coeff h (by linarith) (wz.symm ▸ r.mpos.le),wz]
    exact le_of_eq (by ring)

end Rig

lemma Rig.makeClear {J : Type} [Finite J] (hτ : 0 < τ) (ht : τ ≤ 1/100)
    (T : ℝ) (K : Level) {δ : ℝ} (hδ : 0 < δ)
    (A : J → Pole) (hn : ∀ k, 0 ≤ A k) (ha : ∀ k, (A k).IsAnchor) :
    ∃ r : Rig τ, r.Fresh T K δ ∧ (∀ k, r.Mobile (A k)) ∧ ∀ k, r.Clear (A k) := by
  obtain ⟨S,h⟩ := fresh_after A
  obtain ⟨r,f,m⟩ := make hτ ht (max T S) K hδ A hn ha
  exact ⟨r,⟨fun _ => (f.after _).mono (le_max_left ..),f.level,f.thin⟩,
    m,fun k => ⟨fun n => off_apart (hn k) (Tick.nonneg _)
      (h _ ((f.after n).mono (le_max_right ..)) k)⟩⟩

theorem Loaded.anchor {x z : I} (l : Loaded o c V) (h : x ≠ z) (hτ : 0 < τ) (ht : τ ≤ 1/100)
    (ha : P.IsAnchor) (hw : mass P = (0:ℝ)) :
    ∃ m, 0 < m ∧ NearRanks o c (Strip o x z (mass P⁺) m) (40*τ)
      (imprint V 0 (oneAx x P)) (imprint V 0 (oneAx z P)) := by
  let A (b : Bool) := cond b P⁺ P⁻
  have hn : ∀ b, 0 ≤ A b := Bool.forall_bool.mpr ⟨negPart_nonneg _,posPart_nonneg _⟩
  have zero : (0 : Pole).IsAnchor := fun _ => rfl
  obtain ⟨r,-,m,d⟩ := Rig.makeClear hτ ht 0 Classical.ofNonempty one_pos A hn
    (Bool.forall_bool.mpr ⟨ha.neg.sup zero,ha.sup zero⟩)
  have w : mass (A false) = mass (A true) := by
    symm
    rw [← sub_eq_zero,← map_sub]
    exact (congrArg _ (posPart_sub_negPart P)).trans hw
  have g := Rig.anchor l h (m true) (m false) (d true) (d false) w
  rw [show A true - A false = P from posPart_sub_negPart P] at g
  exact ⟨_, r.mpos,g⟩

/-!
## Anchor compensation and shadows for the single-seam case
-/

lemma mu_nonneg (h : 0 ≤ q) : 0 ≤ q.mu := Profile.mu_nonneg h
lemma transpose_mu_nonneg (h : 0 ≤ q) : 0 ≤ q.transpose.mu :=
  Profile.mu_nonneg ((Profile.transpose_nonneg _).mpr h)

/-- Packet with anchor compensation. -/
structure Packet (q : Seam) where
  nn : 0 ≤ q
  nul : q ∈ nulls Seam
  A : Pole
  H : Pole
  na : 0 ≤ A
  nh : 0 ≤ H
  left : A.IsAnchor
  right : H.IsAnchor
  wa : mass A = q.mu
  wh : mass H = q.transpose.mu

lemma Packet.exists_packet (hp : 0 ≤ q) (hn : q ∈ nulls Seam) :
    Nonempty (Packet q) := by
  obtain ⟨_,an,aa,aw⟩ := exists_anchor_nonneg (mu_nonneg hp)
  obtain ⟨_,bn,ba,bw⟩ := exists_anchor_nonneg (transpose_mu_nonneg hp)
  exact ⟨⟨hp,hn,_,_,an,bn,aa,ba,aw,bw⟩⟩

namespace Rig
variable {s t : ℝ} {p : Packet q}

structure Deck (r : Rig τ) (p : Packet q) (s : ℝ) where
  mobile : r.Mobile p.A
  clear : r.Clear p.A
  run : TickRun
  P : Fin run.n → Pole
  R : ℕ → Pole
  length : mass run.pole = s + τ
  moves (k) : r.Mobile (P k)
  covers (k) : q.Covers (P k) (run.tick k).pole
  wp (k) : mass (P k) = (q.mu - τ)⁺
  off (k) : Off (R k) run.pole
  back (k) : q.Covers (r.Z k).pole (R k)
  wr (k) : mass (R k) = (q.transpose.mu - τ)⁺
  extendsR : R 0 ≤ p.H

theorem Deck.smaller (d : r.Deck p s) (ht : 0 ≤ t) (le : t ≤ s) :
    Nonempty (r.Deck p t) := by
  have pos := r.pos
  have a : 0 < t + τ := by linarith
  have b : 0 < s + τ := by linarith
  have hu := div_pos a b
  have hu1 := (div_le_one b).mpr (add_le_add le (le_refl τ))
  let run' := d.run.scale _ hu
  have lr : run'.pole ≤ d.run.pole := by
    rw [TickRun.scale_pole]
    exact smul_le_of_le_one_left d.run.nonneg hu1
  refine ⟨⟨d.mobile,d.clear,run',d.P,d.R,?_,d.moves,?_,d.wp,
    (fun k => (d.off k).mono_right run'.nonneg lr),d.back,d.wr,d.extendsR⟩⟩
  · have w : d.run.pole.width = s + τ := d.length
    rw [TickRun.scale_pole,Pole.mass_eq_width,Pole.width_smul,w,div_mul_cancel₀ _ b.ne']
  · intro k
    exact (d.covers k).mono le_rfl le_rfl (Tick.scale_le _ hu hu1) (d.covers k).left (Tick.isAnchor _)

theorem Deck.backX (d : r.Deck p s) (k) :
    q.Covers (r.X k).pole (d.R k) :=
  (d.back k).mono le_rfl (r.le k) le_rfl (Tick.isAnchor _) (d.back k).right

private theorem points (hτ : 0 < τ) (hp : 0 ≤ q) (run : TickRun) :
    ∃ (T : ℝ) (F : Level) (δ : ℝ), 0 < δ ∧
      ∀ y : Tick, y.pole.After T → F ≤ y.cell.F → y.Thin δ →
        ∃ R, Off R run.pole ∧ q.Covers y.pole R ∧ mass R = (q.transpose.mu-τ)⁺ := by
  obtain ⟨t,ht⟩ := RefinesPole.after_const Pole run.pole
  obtain ⟨F,r,δ,hδ,-,h⟩ := q.transpose.smooth.thin ((Profile.transpose_nonneg _).mpr hp) hτ
  refine ⟨t+r,F,δ,hδ,?_⟩
  intro y hy hf hd
  obtain ⟨R,hr,c,w,a⟩ := h y hf hd
  have hl : t+r ≤ y.cell.mid :=
    hy.2 y.cell.center (Tick.pole_inr_pos.mpr y.center_mem).ne'
  have af : R.After t :=
    ⟨c.left,fun u h => by linarith [(abs_le.mp (a u h)).1]⟩
  refine ⟨R,(off_apart run.nonneg hr (ht R af)).symm,?_,w⟩
  simpa using c.transpose

lemma loss {m : ℝ} (h : 0 ≤ m) (hτ : 0 < τ) : (m - τ)⁺ ≤ m :=
  sup_le (sub_le_self _ hτ.le) h

theorem prepare (hτ : 0 < τ) (ht : τ ≤ 1/100)
    (hp : 0 ≤ q) (hn : q ∈ nulls Seam) (hs : 0 ≤ s) :
    ∃ (r : Rig τ) (p : Packet q), Nonempty (r.Deck p s) := by
  obtain ⟨A,an,aa,aw⟩ := exists_anchor_nonneg (mu_nonneg hp)
  obtain ⟨g⟩ := exists_shadowRuns (p := fun _ : Unit => q)
    (fun _ => hp) hτ 0 (fun _ : Unit => s + τ)
  let run := g.run ()
  have length : mass run.pole = s + τ :=
    (g.width ()).trans (posPart_eq_self.mpr (add_nonneg hs hτ.le))
  let P (k : Fin run.n) := g.shadow () k ()
  obtain ⟨T,F,δ,hδ,h⟩ := points hτ hp run
  obtain ⟨r,f,m,c⟩ := makeClear hτ ht T F hδ (fun k => Option.elim k A P)
    (by rintro (_|k); exact an; exact g.nonneg _ _ _)
    (by rintro (_|k); exact aa; exact g.shadow_isAnchor _ _ _)
  choose R off back wr using fun k => h _ (f.after k) (f.level k) (f.thin k)
  obtain ⟨L,nl,al,wl⟩ := exists_anchor_nonneg
    (sub_nonneg.mpr (loss (transpose_mu_nonneg hp) hτ))
  let p : Packet q :=
    ⟨hp,hn,A,L + R 0,an,add_nonneg nl (off 0).left,aa,al.add (back 0).right,
     aw,by rw [map_add,wl,wr,sub_add_cancel]⟩
  exact ⟨r,p,⟨⟨m none,c none,run,P,R,length,
    (fun k => m (.some k)),(fun k => g.covers () k ()),(fun k => g.shadow_width () k ()),
    off,back,wr,le_add_of_nonneg_left nl⟩⟩⟩

end Rig

namespace Packet
variable (p : Packet q)

def shift (p : Packet q) (i j : I) : I → Pole :=
  oneAx i p.A + oneAx j p.H

def mark (p : Packet q) (V : Net (I → Pole) C) (i j : I) : Ranks I :=
  imprint V (SeamTuple.pair i j q) (p.shift i j)

theorem nonneg (i j : I) : 0 ≤ p.shift i j :=
  add_nonneg (oneAx_nn _ p.na) (oneAx_nn _ p.nh)

theorem anchor (i j k : I) : (p.shift i j k).IsAnchor := by
  apply Pole.IsAnchor.add
  · by_cases h : k = i
    · rw [h,oneAx_self]; exact p.left
    · rw [oneAx_ne h]; exact fun _ => rfl
  · by_cases h : k = j
    · rw [h,oneAx_self]; exact p.right
    · rw [oneAx_ne h]; exact fun _ => rfl

@[simp] theorem shift_left (h : i ≠ j) : p.shift i j i = p.A := by simp [shift,h]
@[simp] theorem shift_right (h : i ≠ j) : p.shift i j j = p.H := by simp [shift,h.symm]
@[simp] theorem shift_ne {k} (hi : k ≠ i) (hj : k ≠ j) : p.shift i j k = 0 := by
  simp [shift,hi,hj]

theorem weight (h : i ≠ j) (k) :
    mass (p.shift i j k) = (SeamTuple.pair i j q).offset k := by
  classical
  rw [SeamTuple.offset_pair h]
  by_cases hi : k = i
  · rw [_root_.ite_eq_left hi,hi,p.shift_left h,p.wa]; rfl
  rw [_root_.ite_eq_right hi]
  by_cases hj : k = j
  · rw [_root_.ite_eq_left hj,hj,p.shift_right h,p.wh]; rfl
  rw [_root_.ite_eq_right hj,p.shift_ne hi hj,map_zero]

theorem ready (l : Loaded o c V) (h : i ≠ j) :
    Ready o c V (p.shift i j) (SeamTuple.pair i j q) :=
  ⟨SeamTuple.pair_nonneg _ _ p.nn, l.full h p.nn p.nul, p.weight h⟩

end Packet
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
