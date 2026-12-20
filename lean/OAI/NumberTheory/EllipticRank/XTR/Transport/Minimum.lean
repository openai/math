module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Cheap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

attribute [legal] Forest.bill_leg

private theorem identify {p q b c w : G.R} (coarse : ledgerD ≤ G)
    (hp : 0 ≤ p ∧ p ≤ 2) (hq : 0 ≤ q ∧ q ≤ 2) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hw : 0 ≤ w)
    (score : w + tariff p + tariff q + b + c < fineRate G / 10000) :
    p ≤ 1/1000 ∧ q ≤ 1/1000 ∧ b < fineRate G ∧ c < fineRate G := by
  have k := lt_of_lt_of_le zero_lt_one (costly coarse)
  have := tariff_floor coarse hp.1 hp.2
  have := tariff_floor coarse hq.1 hq.2
  have := mul_nonneg k.le hp.1
  have := mul_nonneg k.le hq.1
  rw [← mul_le_mul_iff_right₀ k (b := p),← mul_le_mul_iff_right₀ k (b := q)]
  constructor; · linarith
  constructor; · linarith
  constructor <;> linarith

variable {J : NSA.Obj.{0}} {tile : J → V.Sector}

theorem plateau [shelf.Small J] (idc : V.IDC iterCap)
    (gap : G < H) (live : ¬ ledgerD.Tiny O.dim.val) (leg : Legal tile)
    (tight : ∀ j, v.Tight (tile j))
    (north : v.north ∈ Set.range tile) (south : v.south ∈ Set.range tile) :
    Nonempty (Plateau v (· ∈ Set.range tile)) := by
  obtain ⟨t,et⟩ := north
  obtain ⟨s,es⟩ := south
  have : Nonempty J := ⟨t⟩
  have := Scale.Small.testable shelf J
  obtain ⟨f⟩ := v.forest idc leg (fun j => bound_tight (tight j))
  obtain ⟨g⟩ := guard f gap leg tight
  obtain ⟨μ,lm,bm,em⟩ := g.mass_est
  obtain ⟨n,n0,en⟩ := f.root t
  obtain ⟨d,d0,ed⟩ := f.root s
  let z i := g.charge (f.y i)
  have lz : Legal z := g.leg
  let p i := z i + (1 - μ i)
  let q i := z i + μ i
  let w (r : f.I ×ᵢ f.I) := v.flow (f.y (ifst r)) (f.y (isnd r))
  have lw : Legal w := v.flow_leg (by legal) (by legal) (fun _ => f.safe _) (fun _ => f.safe _)
  let score i j := load (w (ipair i j)) + tariff (p i) + tariff (q j) + f.bill i + f.bill j
  have : Nonempty (f.I ×ᵢ f.I) := ⟨ipair n d⟩
  obtain ⟨i,j,min⟩ : ∃ i j, ∀ a b, score i j ≤ score a b := by
    obtain ⟨r,hr⟩ := Legal.exists_min (f := fun r : f.I ×ᵢ f.I =>
      score (ifst r) (isnd r)) (by unfold score p q; legal)
    exact ⟨ifst r, isnd r, fun a b => by simpa using hr (ipair a b)⟩
  have root : score n d < fineRate G / 10000 := by
    have zn : g.charge (f.y n) = 0 := by rw [en,g.root]
    have zd : g.charge (f.y d) = 0 := by rw [ed,g.root]
    have pn : p n = 0 := by
      dsimp [p,z]
      rw [zn, em _ (by rw [zn]; norm_num),en,et,mass_north _ (dim_pos live)]
      ring
    have qd : q d = 0 := by
      dsimp [q,z]
      rw [zd, em _ (by rw [zd]; norm_num),ed,es,mass_south]
      ring
    have bn : f.bill n = 0 := by rw [Forest.bill,n0]; push_cast; simp
    have bd : f.bill d = 0 := by rw [Forest.bill,d0]; push_cast; simp
    simpa [score,w,en,ed,et,es,pn,qd,tariff,bn,bd] using load_small v.coarse (v.flow_bound live)
  have zu r : 0 ≤ z r ∧ z r ≤ 1 := ⟨g.nn (Set.mem_range_self _),g.peak _⟩
  obtain ⟨cp,cq,bi,bj⟩ := identify v.coarse
    (p := p i) (by unfold p; constructor <;> linarith only [bm i,zu i])
    (q := q j) (by unfold q; constructor <;> linarith only [bm j,zu j])
    (f.bill_nn i) (f.bill_nn j) (load_nn _) ((min n d).trans_lt root)
  have zi : z i ≤ 1/1000 := by unfold p at cp; linarith only [cp,bm i]
  have zj : z j ≤ 1/1000 := by unfold q at cq; linarith only [cq,bm j]
  have si := f.early bi
  have sj := f.early bj
  have ci := zi.trans (show (1:G.R)/1000 ≤ 1/4 by norm_num)
  have cj := zj.trans (show (1:G.R)/1000 ≤ 1/4 by norm_num)
  refine ⟨⟨live,f.y i,f.y j,g.charge,g.warm,
    fun m => g.move si zi m, fun m => g.move sj zj m,
    fun h => g.warm_tight h,fun h => g.nn h.1,?_,?_,?_,
    fun a b c d => g.warm_compare a b c d,?_⟩⟩
  · rw [high,← em _ ci]; exact cp
  · rw [low,← em _ cj]; exact cq
  · rintro _ ⟨r,rfl⟩
    exact g.root _
  have bridge {a b} (ca : z a ≤ 1/4) (cb : z b ≤ 1/4) :
      score a b = v.cost g.charge (f.y a) (f.y b) + f.bill a + f.bill b := by
    simp [score,w,p,q,z,cost,high,low,em _ ca,em _ cb]
  intro a b ma mb
  obtain ⟨u,tu,rfl⟩ := f.step i si a ma
  obtain ⟨r,tr,rfl⟩ := f.step j sj b mb
  have h := min u r
  rw [bridge ci cj,bridge (g.move si zi ma).2 (g.move sj zj mb).2,
    f.bill_pay tu,f.bill_pay tr] at h
  linarith only [h]

end OAI.NumberTheory.RankCircuits.XTR.Vertical
