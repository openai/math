module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Dime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Table

/-!
# Running the substitution account

How the budgets translate to boxes and generator counts.
For actual support estimates (before taking powers) we track
`Covers`: a bid along with support bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

structure Hall (s : Scale) (I : Type) {K : Type} [Fintype K] (P : K → Pencil)
    (R : Type*) [CommRing R] [Algebra ℚ R] where
  i : I
  C : ℕ
  le : C ≤ s.t
  f : Filtration (Coord I K) R
  z : Step f s.N
  d : Dime f P i s.N C

section
variable {I K : Type}

lemma gap_le {h h' δ : ℝ} {w w' : K → ℝ} (i : I)
    (hδ : 0 ≤ δ) (hh : h ≤ h' + δ) (hw : ∀ k, w k ≤ w' k + δ) :
    onAxis i (charge h w) ≤ onAxis i (charge h' w') + Box.ball δ := by
  have aux {a b : ℝ} (e : a ≤ b + δ) : seg 0 a ≤ seg 0 b + seg (-δ) δ := by
    refine ⟨by simpa using hδ,?_⟩
    rw [NonemptyInterval.snd_add,seg_snd (neg_le_self hδ)]
    exact max_le (e.trans (add_le_add_left (le_max_left ..) _))
      (add_nonneg (le_max_right ..) hδ)
  rintro ⟨j,k⟩
  rw [Pi.add_apply]
  rcases eq_or_ne j i with rfl|h
  · rw [onAxis_same,onAxis_same]
    cases k with
    | none => exact aux hh
    | some k => exact aux (hw k)
  · simp [h]
    exact Box.ball_nonneg hδ _

lemma charge_le {h δ : ℝ} {w : K → ℝ} (i : I)
    (hδ : 0 ≤ δ) (hh : h ≤ δ) (hw : ∀ k, w k ≤ δ) :
    onAxis i (charge h w) ≤ Box.ball δ := by
  simpa using gap_le (h':=0) (w':=0) i hδ (show h ≤ _ by simpa)
    (fun k => by simpa using hw k)

end

variable {s : Scale} {I K : Type} [Fintype K] {P : K → Pencil}
  {R : Type*} [CommRing R] [Algebra ℚ R] (v : Hall s I P R)
variable {h h' F F' : ℝ} {w w' : K → ℕ} {x y : R}

namespace Hall

def cost (h : ℝ) (w : K → ℕ) :=
  onAxis v.i (charge (h/s.D) (fun k => (w k : ℝ)/s.D))

@[simp] lemma cost_zero : v.cost 0 0 = 0 := by
  simp [cost,show (fun _ : K => (0:ℝ)) = 0 from rfl]

lemma cost_mono (hh : h ≤ h') (hw : w ≤ w') :
    v.cost h w ≤ v.cost h' w' :=
  onAxis_mono (charge_mono (div_le_div_of_nonneg_right hh s.D0.le)
    (fun k => div_le_div_of_nonneg_right (Nat.cast_le.mpr (hw k)) s.D0.le))

lemma cost_add (hh : 0 ≤ h) (hh' : 0 ≤ h') :
    v.cost h w + v.cost h' w' = v.cost (h+h') (w+w') := by
  have nn (w : K → ℕ) : 0 ≤ fun k => (w k : ℝ)/s.D :=
    fun _ => div_nonneg (Nat.cast_nonneg _) s.D0.le
  unfold cost
  rw [← onAxis_add,charge_add_charge (div_nonneg hh s.D0.le) (nn w)
    (div_nonneg hh' s.D0.le) (nn w')]
  simp only [Pi.add_apply,Nat.cast_add,add_div]
  rfl

lemma cost_nsmul (hh : 0 ≤ h) (n : ℕ) :
    v.cost (n*h) (n • w) = n • v.cost h w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,Nat.cast_succ,add_mul,one_mul,← v.cost_add _ hh,ih]
    positivity

def Tiny (x : R) := v.f.Has x (window s.N (s.t^6))

lemma tiny (hx : v.f.Has x (window s.N v.C)) : v.Tiny x :=
  hx.mono (window_mono (v.le.trans (Nat.le_self_pow (by decide) _)))

def rules : Rules s K R where
  Shift h w x := ∃ a, pointBox (loc s.N a) ≤ v.cost h w ∧ x = v.z.z a
  Tiny := v.Tiny

abbrev Ledger := Book v.rules

end Hall

def Scale.padding {d : Type} (s : Scale) (F : ℝ) : Box d :=
  Box.ball (F * s.t^6 / s.N)

lemma Scale.padding_mono {d : Type} (hF : 0 ≤ F) (hle : F ≤ F') :
    s.padding (d:=d) F ≤ s.padding F' :=
  Box.ball_mono (by positivity) (by gcongr)

structure Covers {v : Hall s I P R} (b : v.Ledger) (h : ℝ) (w : K → ℕ) (F : ℝ) (x : R) : Prop where
  bid : Bid b h w F x
  has : v.f.Has x (v.cost h w + s.padding F)

variable {v} {b : v.Ledger}

namespace Covers

lemma zero (hh : 0 ≤ h) (hF : 0 ≤ F) : Covers b h w F 0 :=
  ⟨.zero hh hF, v.f.zero _⟩

lemma one : Covers b 0 0 0 1 :=
  ⟨.one, by simpa [Scale.padding] using v.f.one⟩

lemma mono (hx : Covers b h w F x) (hh : h ≤ h') (hw : w ≤ w') (hc : F ≤ F') :
    Covers b h' w' F' x :=
  ⟨hx.bid.mono hh hw hc,hx.has.mono (add_le_add (v.cost_mono hh hw)
    (Scale.padding_mono hx.bid.budget hc))⟩

lemma add (hx : Covers b h w F x) (hy : Covers b h w F y) :
    Covers b h w F (x+y) :=
  ⟨hx.bid.add hy.bid,hx.has.add hy.has⟩

lemma mul (hx : Covers b h w F x) (hy : Covers b h' w' F' y) :
    Covers b (h+h') (w+w') (F+F') (x*y) := by
  refine ⟨hx.bid.mul hy.bid,(hx.has.mul hy.has).mono ?_⟩
  have := hx.bid.budget
  have := hy.bid.budget
  unfold Scale.padding
  rw [add_add_add_comm,v.cost_add hx.bid.nonneg hy.bid.nonneg,add_mul,add_div,
    Box.ball_add] <;> positivity

end Covers

lemma Plan.tiny {p : v.Ledger → Prop} (hx : v.Tiny x) :
    Plan 1 p fun b => Covers b 0 0 1 x :=
  (buy hx).map fun _ _ bid => ⟨bid,by
    simpa [Scale.padding,Hall.Tiny,window] using hx⟩

section

variable {G : Type} (D : Dictionary G R) (hD : ∀ x ∈ b.basic, D.Carries x 0)

include hD

lemma Plain.profile (hx : Plain b h w F x) :
    ∃ p, D.eval v.z p = x ∧ D.Profile s.N (v.cost h w) F 0 p := by
  induction hx with
  | zero => exact ⟨0,map_zero _,.zero⟩
  | one => rw [v.cost_zero]; exact ⟨1,map_one _,.one⟩
  | basic hx =>
    rw [v.cost_zero]
    exact ⟨_,(hD _ hx).eval_letter _,D.letter_profile _ _ _⟩
  | shift _ hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    exact ⟨_,D.eval_z _ _,(Dictionary.Profile.z a).mono ha le_rfl le_rfl⟩
  | mono _ hh hw hc ih =>
    obtain ⟨p,e,pf⟩ := ih
    exact ⟨p,e,pf.mono (v.cost_mono hh hw) hc le_rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨p,rfl,pf⟩ := ih; obtain ⟨q,rfl,pf'⟩ := ih'
    exact ⟨p+q,map_add ..,pf.add pf'⟩
  | mul hx hy ih ih' =>
    obtain ⟨p,rfl,pf⟩ := ih; obtain ⟨q,rfl,pf'⟩ := ih'
    rw [← v.cost_add hx.nonneg.1 hy.nonneg.1]
    exact ⟨p*q,map_mul ..,pf.mul pf'⟩

end

def Claim (b : v.Ledger) (ε : ℝ) (x : R) (B : Box (Coord I K)) : Prop :=
  ∃ h w, Covers b h w ((s.t:ℝ)^12) x ∧ v.cost h w ≤ B + Box.ball ε

variable {ε : ℝ}

lemma Plan.small_claim {p : v.Ledger → Prop} (hx : v.f.Has x (window s.N v.C)) (hε : 0 ≤ ε) :
    Plan 1 p fun b => Claim b ε x 0 :=
  (tiny (v.tiny hx)).map fun _ _ hx =>
    ⟨_,_,hx.mono le_rfl le_rfl (one_le_pow₀ s.t1),by simpa using Box.ball_nonneg hε⟩

lemma Plan.offer (ht : s.t = param K s.N) (hε : 0 ≤ ε)
    (limit : (s.t:ℝ)^18 ≤ ε/2 * s.N)
    {q : v.Ledger → Prop} (hq : Plan (s.N * s.t^30) (fun _ => True) q) :
    Offer v.f s.N (s.N * gauge K s.N) 0 (gauge K s.N) fun _ D =>
      ∃ b, q b ∧ ∀ x B, Claim b (ε/2) x B → Powered v.z D ε x B := by
  obtain ⟨b,⟨nb,nr,sound⟩,hq,reb⟩ := hq.run
  have hg : gauge K s.N = s.t^30 := by rw [gauge,ht]
  rw [hg]
  refine ⟨b.basic,∅,nb,by simp,fun x hx => ?_,by simp,fun G D hD _ =>
    ⟨b,hq,fun x B h => ?_⟩⟩
  · have hx : v.Tiny x := sound.1 x hx
    exact hx.mono (window_mono (Nat.pow_le_pow_right s.tpos (by decide)))
  obtain ⟨h,w,c,hc⟩ := h
  have e0 : 0 ≤ ε/2 := by positivity
  constructor
  · have hp : s.padding (d:=Coord I K) ((s.t:ℝ)^12) ≤ Box.ball (ε/2) :=
      Box.ball_mono (by positivity) ((div_le_iff₀ s.N0).mpr (by rw [← pow_add]; exact limit))
    apply c.has.mono
    simpa [add_assoc,Box.ball_add e0 e0] using add_le_add hc hp
  let k := 2 ^ Scale.boost b.surcharge
  obtain ⟨p,eq,pf⟩ := (Book.decode sound reb (c.bid.pow k)).profile D hD
  rw [v.cost_nsmul c.bid.nonneg] at pf
  refine ⟨k,⟨_,rfl⟩,s.boost_bound ((Book.surcharge_le sound).trans (Nat.mul_le_mul_right _ nr)),
    p,eq,pf.mono (nsmul_le_nsmul_right
      (hc.trans (add_le_add le_rfl (Box.ball_mono e0 (by linarith)))) _) ?_ le_rfl⟩
  rw [hg,Nat.cast_pow s.t]
  calc
    _ ≤ k * ((s.t:ℝ)^12 + 1) := by
      rw [mul_add,mul_one]
      exact add_le_add le_rfl (Nat.cast_le.mpr (Scale.boosted _).le)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [show 30=12+18 from rfl,pow_add]
      have hh : (64:ℝ) ≤ (s.t:ℝ)^18 :=
        s.big'.trans (le_self_pow₀ s.t1 (by decide))
      nlinarith only [hh,show (1:ℝ) ≤ (s.t:ℝ)^12 from one_le_pow₀ s.t1]


/-!
## Monomial shifts on narrow pieces

Inside their (window-enlarged) assigned box, we can use *any* point in a
small box certifying narrowness. Project it back to the assigned box, then
round down.
-/

lemma Coupon.small {d : Type} {f : Filtration d R} {N C : ℕ} {B : Box d}
    (hx : Coupon f N C x B) :
    ∃ S ≤ B + window N C, f.Has x S ∧ ∀ j, (S j).length ≤ (C:ℝ) / N := by
  obtain ⟨g,S,h,w⟩ := hx
  refine ⟨_,Box.clip_le,h.clip g, fun j => ?_⟩
  rcases clipInto_or (s:=S j) (t:=(B + window N C : Box d) j) with a|a
  · exact (length_mono a).trans (w j)
  · exact a.trans_le (by positivity)

open NonemptyInterval

private lemma single_proj {S B : NonemptyInterval ℝ} {N : ℕ} {e t : ℝ}
    (hN : 0 < N) (hz : B.fst = 0) (he : 0 ≤ e)
    (hle : S ≤ B + seg (-e) e) (hw : S.length ≤ e) (ht : t ∈ S) :
    let z := Set.projIcc _ _ B.fst_le_snd t
    let y := (index N (z:ℝ) : ℝ) / N
    y ∈ B ∧ -(e+1/N) ≤ S.fst + -y ∧ S.snd + -y ≤ e+1/N := by
  intro z y
  have hl : y ≤ z := (le_index hN).mp le_rfl

  have hu : (z:ℝ) ≤ y + 1/N := by unfold y; rw [← add_div]; exact ((index_le hN).mp le_rfl).le
  refine ⟨⟨?_,hl.trans z.property.2⟩,?_,?_⟩
  · have : 0 ≤ index N (z:ℝ) := by
      simpa using index_mono (N:=N) (hz.symm.trans_le z.property.1)
    rw [hz]; unfold y; positivity
  · have : (z:ℝ) ≤ S.fst + e := max_le
      (by have := hle.1; rw [fst_add,seg_toProd] at this; linarith)
      ((min_le_right _ _).trans (ht.2.trans (by unfold length at hw; linarith)))
    linarith [show (0:ℝ) ≤ 1/N by positivity]
  · have : S.snd - e ≤ (z:ℝ) := le_trans (le_min
      (by have := hle.2; rw [snd_add,seg_snd (neg_le_self he)] at this; linarith)
      (by unfold length at hw; linarith [ht.1])) (le_max_right _ _)
    linarith

lemma shift_piece {d : Type} {N C : ℕ} {S B : Box d} (hN : 0 < N) (hz : B.lo = 0)
    (hle : S ≤ B + window N C) (hw : ∀ j, (S j).length ≤ (C:ℝ) / N)
    {t : d → ℝ} (ht : pointBox t ≤ S) :
    let a := idx N (fun j => Set.projIcc _ _ (B j).fst_le_snd (t j))
    pointBox (loc N a) ≤ B ∧ S + pointBox (loc N (-a)) ≤ window N (C+1) := by
  intro a
  have p (j) := single_proj hN (congrFun hz j)
    (show (0:ℝ) ≤ C/N by positivity) (hle j) (hw j) (ht j)
  refine ⟨fun j => (p j).1,?_⟩
  rw [loc_neg,window,Box.le_ball (by positivity),Nat.cast_add,Nat.cast_one,add_div]
  exact fun j => (p j).2

lemma Plan.coupon {p : v.Ledger → Prop} (hh : 0 ≤ h)
    (hx : Coupon v.f s.N v.C x (v.cost h w)) :
    Plan 1 p fun b => Bid b h w 1 x := by
  by_cases he : x = 0
  · subst x
    exact free fun _ _ => .zero hh (by norm_num)
  obtain ⟨S,hle,hs,hw⟩ := hx.small
  obtain ⟨t,ht⟩ : ∃ t, pointBox t ≤ S :=
    ⟨S.lo,fun j => ⟨le_rfl,(S j).fst_le_snd⟩⟩
  have hz : (v.cost h w).lo = 0 := by
    funext j
    unfold Box.lo Hall.cost onAxis
    split
    · cases j.2 <;> rfl
    · rfl
  obtain ⟨a,ha,hs'⟩ : ∃ a, pointBox (loc s.N a) ≤ v.cost h w ∧
      S + pointBox (loc s.N (-a)) ≤ window s.N (v.C + 1) :=
    ⟨_,shift_piece s.Npos hz hle hw ht⟩
  have hc : v.C + 1 ≤ s.t^6 := by
    refine lt_of_le_of_lt v.le ?_
    simpa using Nat.pow_lt_pow_right (show 1 < s.t from le_trans (by decide) s.big)
      (show 1 < 6 by decide)
  have sm : v.Tiny (x * v.z.z (-a)) :=
    (hs.mul (v.z.has_z _)).mono (hs'.trans (window_mono hc))
  refine (buy sm).map fun b _ paid => ?_
  have shift : Plain b h w 0 (v.z.z a) := .shift hh ⟨a,ha,rfl⟩
  simpa [mul_assoc,← v.z.z_add] using paid.mul shift.bid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
