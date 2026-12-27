module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.LocalCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Tariff.Tariff

/-!
# Price of global chart motions
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open P2 Geo Tape Real Filter Common

variable {O : Type} [CommRing O] {n g : ℕ} {M : Sketch O n}

namespace Tape

open Sketch

variable {K : Level} {i : O →+* K}


/-- View a global point as constant tape. -/
def still (g : ℕ) (x : M.G.pt i) : M.G.pt (tapeBase g i) :=
  M.G.map ink rfl x

/-- View the trajectory as a tape. -/
def path (g : ℕ) (u : Visit M i) : M.G.pt (tapeBase g i) :=
  M.G.map (g := tapeBase g i) MvPowerSeries.C rfl u.arc

/-- Universal jet increment. -/
def jetStep (P : M.Pins g) (i : O →+* K) : M.G.pt (tapeBase g i) :=
  P.delta (PowerSeries.C.comp i)

/-- Jet at x with motion u. -/
def run (P : M.Pins g) (u : Visit M i) (x : M.G.pt i) : M.G.pt (tapeBase g i) :=
  P.jet (u.loc x)


def funded (d : Tariff K) (x : M.G.pt i) : Prop :=
  ∃ a, M.Coords x a ∧ (∃ j, a j = 1) ∧ ∀ v j, v.abs (a j) ≤ exp (d v)

lemma funded_mono {d d' : Tariff K} {x : M.G.pt i} (h : funded d x) (le : d ≤ d') :
    funded d' x := by
  obtain ⟨a,ha,hj,e⟩ := h
  exact ⟨a,ha,hj,fun v j => (e v j).trans (exp_le_exp.mpr (le v))⟩


lemma tip_base (g : ℕ) (i : O →+* K) : tip.comp (tapeBase g i) = i := by
  ext; simp [tapeBase]


def start (M : Sketch O n) {g : ℕ} {i : O →+* K} :
    M.G.pt (tapeBase g i) →+ M.G.pt i :=
  M.G.map tip (tip_base g i)

lemma start_still (x : M.G.pt i) : start M (still g x) = x := by
  rw [start, still, GS.map_map]
  refine Eq.trans ?_ (M.G.map_id x)
  apply M.G.map_congr
  ext
  simp

lemma start_path (u : Visit M i) : start M (path g u) = u.center := by
  rw [start,path,GS.map_map,← u.spec]
  exact M.G.map_congr (by ext; simp [tip]) _

lemma start_jetStep (P : M.Pins g) (i : O →+* K) :
    start M (jetStep P i) = 0 :=
  P.zero_map_delta (i := PowerSeries.C.comp i) (i' := i) (tip (g := g) (R := K)) (tip_base g i) (by simp [tip])


lemma run_eq (P : M.Pins g) (u : Visit M i) (x : M.G.pt i) :
    run P u x = still g x + path g u + jetStep P i := by
  rw [run,Pins.jet,Visit.loc,map_add,GS.map_map]
  rfl

lemma start_run (P : M.Pins g) (u : Visit M i) (x : M.G.pt i) :
    start M (run P u x) = x + u.center := by
  rw [run_eq,map_add,map_add,start_still,start_path,start_jetStep,add_zero]


lemma path_coord {P : M.Pins g} {t : Visit M i} {w : M.G.pt i}
    (hw : P.Good w) (ht : P.Line t (P.coord w)) (j) :
    P.coord (path g t) j = P.coord (still g t.center) j +
      MvPowerSeries.C PowerSeries.X * P.coord (still g w) j := by
  rw [path,still,still, ← Pins.map_coord ht.here,ht.line,
    ← Pins.map_coord ht.good.here, ← Pins.map_coord hw.here,map_add,map_mul]
  rfl


lemma run_shift (P : M.Pins g) {u t : Visit M i}
    (e : u.arc = M.G.map PowerSeries.C rfl (u.center - t.center) + t.arc)
    (x : M.G.pt i) :
    run P u x = still g (x + (u.center - t.center)) + (path g t + jetStep P i) := by
  rw [run_eq,path,path,e,map_add,GS.map_map,still,still,map_add,add_assoc,add_assoc,add_assoc]
  rfl


lemma infinity_one (v : Place K) : Tariff.infinity K 1 v = cap v := by
  cases v <;> simp [cap]

end Tape


namespace Watch

open Sketch Ultra

structure Fund (K : ℕ → Level) where
  d : ∀ k, Tariff (K k)
  cap_le (k : ℕ) (v) : cap v ≤ d k v


namespace Fund

variable {K : ℕ → Level} (F : Fund K)

lemma nn : 0 ≤ F.d := fun k v => (cap_nonneg _).trans (F.cap_le k v)

def watch : Watch K where
  r := 0
  sees _ _ := True
  ok d := 0 ≤ d ∧ ∃ C : ℝ, ∀ k, (d k).total ≤ C * (F.d k).total
  zero := ⟨le_rfl,0,by simp⟩
  add := by
    rintro _ _ ⟨ha,C,h⟩ ⟨hb,D,h'⟩
    refine ⟨add_nonneg ha hb,C+D,fun k => ?_⟩
    rw [Pi.add_apply,Tariff.total_add,add_mul]
    exact add_le_add (h k) (h' k)
  pos := And.left
  safety := ⟨F.d,⟨F.nn,1,by simp⟩,fun k v _ => F.cap_le k v⟩


lemma ok : F.watch.ok F.d := ⟨F.nn,1,by simp⟩


lemma eventual {d} (hd : F.watch.ok d) :
    ∀ᶠ k in horizon, (d k).total ≤ (k+1 : ℝ) * (F.d k).total := by
  obtain ⟨C,hC⟩ := hd.2
  filter_upwards [horizon_le (eventually_ge_atTop ⌈C⌉₊)] with k hk
  have := (Nat.ceil_le.mp hk)
  exact (hC k).trans (mul_le_mul_of_nonneg_right (by linarith) (Tariff.total_nonneg (F.nn k)))


instance : IsLocalHom (F.watch.vault g).subtype where
  map_nonunit x hx := by
    classical
    obtain ⟨a,⟨d,hd,h⟩,e⟩ := repr_paid x
    change IsUnit x.val at hx
    rw [← e,skyline,mk_unit] at hx
    let L k := Tariff.logabs (tip (a k))
    let c k := if L k ≤ d k then d k - L k else d k
    have hc : F.watch.ok c := by
      obtain ⟨C,hC⟩ := hd.2
      refine ⟨fun k => ?_,C,fun k => ?_⟩
      · unfold c
        split
        · exact sub_nonneg.mpr (by assumption)
        · exact hd.1 k
      · unfold c L
        split <;> simpa using hC k
    refine isUnit_vault x e hc ?_
    filter_upwards [hx,h] with k u hk
    have hz : tip (a k) ≠ 0 := (u.map tip).ne_zero
    have le : L k ≤ d k := by
      intro v
      unfold L
      rw [← exp_le_exp, Tariff.exp_logabs hz]
      exact (hk v trivial).bound_tip
    refine ⟨hz,fun v _ => ?_⟩
    rw [map_inv₀, ← Tariff.exp_logabs hz, ← exp_neg,exp_le_exp,
      show c k = d k - L k from _root_.ite_eq_left le,Finsupp.sub_apply]
    exact neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left (hd.1 k v))


instance : IsLocalRing (F.watch.vault g) :=
  (F.watch.vault g).subtype.domain_isLocalRing


variable {i : ∀ k, O →+* K k}

lemma backing {T : Set O} (gen : Subring.closure T = ⊤)
    (hc : ∀ k v, Cover T (i k) v (F.d k v)) :
    F.watch.Backing (fun k => tapeBase g (i k)) :=
  backing_of_gen T gen fun z hz =>
    ⟨_,F.ok,.of_forall fun k v _ => Gauge.const ((hc k v).le z hz)⟩


variable (h : F.watch.Backing (fun k => tapeBase g (i k)))

lemma cheap_still {x : ∀ k, M.G.pt (i k)} (hx : ∀ k, funded (F.d k) (x k)) :
    h.Cheap (fun k => still g (x k)) := by
  choose a ha hj hle using hx
  let b := fun k => ink (g := g) ∘ a k
  have paid j : F.watch.Paid (fun k => b k j) :=
    ⟨_,F.ok,.of_forall fun k v _ => Gauge.const (hle k v j)⟩
  let A j := (paid j).file
  obtain ⟨j,he⟩ := Station.eventually_some hj
  have e : A j = 1 := by
    apply Subtype.ext
    change skyline (fun k => ink (g := g) (a k j)) = 1
    rw [← map_one skyline]
    exact (mk_eq _).mpr (he.mono fun k hk => by rw [hk,map_one]; rfl)
  obtain ⟨X,eX,_⟩ := h.from_coords (x := fun k => still g (x k)) (a := b)
    (fun k => (ha k).map ink rfl) A (fun _ => rfl) ⟨j,by rw [e]; exact isUnit_one⟩
  exact ⟨X,eX⟩


variable [IsNoetherianRing O] (P : M.Pins g)


omit [IsNoetherianRing O] in
private lemma tip_eq {k : ℕ} {x y : M.G.pt (tapeBase g (i k))}
    (e : start M x = start M y) :
    M.G.map (g := tip.comp (tapeBase g (i k))) tip rfl x = M.G.map tip rfl y := by
  suffices ∀ (z : O →+* K k) (hz : tip.comp (tapeBase g (i k)) = z),
      M.G.map tip hz x = M.G.map tip hz y → _ from this _ (tip_base g (i k)) e
  rintro _ rfl; exact id

lemma cheap_jet : h.Cheap (fun k => jetStep P (i k)) := by
  have h0 : h.Cheap (M := M) (fun _ => 0) := ⟨0, by rw [map_zero,vista_zero]⟩
  refine h0.follows (P := P) (fun k => P.good_zero _)
    (fun k => (P.isDelta_delta _).here)
    (fun k => tip_eq ?_) (fun j => ?_)
  · rw [start_jetStep,map_zero]
  · have e : (fun k => P.coord (jetStep P (i k)) j) = (fun _ => MvPowerSeries.X j) :=
      funext fun k => congrFun (P.isDelta_delta _).eqn j
    rw [e]
    refine ⟨0,F.watch.zero,.of_forall fun k v _ => ?_⟩
    exact Gauge.variable_outer (by change 0 ≤ (0:ℝ)+0; norm_num) j


lemma cheap_path {t : ∀ k, Visit M (i k)} {w : ∀ k, M.G.pt (i k)}
    (hw : ∀ k, P.Good (w k)) (ht : ∀ k, P.Line (t k) (P.coord (w k)))
    (fw : ∀ k, funded (F.d k) (w k)) (ft : ∀ k, funded (F.d k) (t k).center) :
    h.Cheap (fun k => path g (t k)) := by
  have g₁ k : P.Good (still g (w k)) := (hw k).map ink rfl
  have g₂ k : P.Good (still g (t k).center) := (ht k).good.map ink rfl
  have cw := F.cheap_still h fw
  have ct := F.cheap_still h ft
  refine ct.follows g₂ (fun k => (ht k).here.map _ _) (fun k => tip_eq ?_) (fun j => ?_)
  · rw [start_path,start_still]
  · rw [funext (fun k => path_coord (hw k) (ht k) j)]
    exact (ct.paid_coord (fun k => (g₂ k).here) j).add
      (Paid.mul (a := fun _ => MvPowerSeries.C PowerSeries.X)
        ⟨_,F.watch.zero,.of_forall fun k v _ => Gauge.variable_inner (by
          change 0 ≤ (0:ℝ)+0; norm_num)⟩
        (cw.paid_coord (fun k => (g₁ k).here) j))


include h in
lemma uniform {t : ∀ k, Visit M (i k)} {w : ∀ k, M.G.pt (i k)}
    (hw : ∀ k, P.Good (w k)) (ht : ∀ k, P.Line (t k) (P.coord (w k)))
    (fw : ∀ k, funded (F.d k) (w k)) (ft : ∀ k, funded (F.d k) (t k).center) :
    ∃ (k : ℕ) (d : Tariff (K k)), 0 ≤ d ∧ d.total ≤ (k+1 : ℝ) * (F.d k).total ∧
      ∀ v, Holds M v (d v) (path g (t k) + jetStep P (i k)) := by
  obtain ⟨d,hd,h'⟩ := ((F.cheap_path h P hw ht fw ft).add (F.cheap_jet h P)).holds
  obtain ⟨k,c,hk⟩ := ((F.eventual hd).and h').exists
  refine ⟨k,d k,F.watch.pos hd k,c,fun v => ?_⟩
  simpa only [show F.watch.r k = 0 from rfl,zero_add] using hk v trivial

end Fund
end Watch


namespace Tape

variable [IsNoetherianRing O]


lemma uniform_line (P : M.Pins g) (S : Set O) (gen : Subring.closure S = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Level) (i : O →+* K) (d : Tariff K),
      (∀ v, Cover S i v (d v)) →
      ∀ (w : M.G.pt i) (t : Visit M i),
        P.Good w → P.Line t (P.coord w) → funded d w → funded d t.center →
        ∃ p : Tariff K, 0 ≤ p ∧ p.total ≤ C * d.total ∧
          ∀ v, Holds M v (p v) (path g t + jetStep P i) := by
  by_contra! fail
  choose K i d cover w t hw ht fw ft fail' using fun k : ℕ => fail (k+1) (by positivity)
  let F : Watch.Fund K := ⟨d,fun k v => (cover k v).cap_le⟩
  obtain ⟨k,p,hp,c,h⟩ := F.uniform (F.backing gen cover) P hw ht fw ft
  obtain ⟨v,hv⟩ := fail' k p hp c
  exact hv (h v)


lemma uniform_motion (P : M.Pins g) (S : Set O) (gen : Subring.closure S = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Level) (i : O →+* K) (d : Tariff K),
      (∀ v, Cover S i v (d v)) →
      ∀ (w : M.G.pt i) (u : Visit M i), P.Cheap w u →
        funded d w → funded d (0 : M.G.pt i) →
        ∃ p : Tariff K, 0 ≤ p ∧ p.total ≤ C * d.total ∧
          ∀ v e, Premium M g i v e → ∀ x, Holds M v (p v + e) (run P u x) := by
  obtain ⟨C,c,H⟩ := uniform_line P S gen
  refine ⟨C,c,?_⟩
  intro K i d cov w u hu fw fz
  obtain ⟨hw,t,ht,sh,line⟩ := hu.split
  have ft : funded d t.center := by
    rcases ht with e|e <;> rw [e]
    · exact fz
    · exact fw
  obtain ⟨p,hp,cp,h⟩ := H K i d cov w t hw line fw ft
  refine ⟨p,hp,cp,fun v e prem x => ?_⟩
  rw [run_shift P sh x]
  exact prem.add (holds_constant _ _ _) (h v)

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
