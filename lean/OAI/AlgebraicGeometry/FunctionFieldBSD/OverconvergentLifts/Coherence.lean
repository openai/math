module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Launch

/-!
# Comparing the lifts

Normalized lifts at all depths were obtained as projections of a
single safe fleet-point. Thus, reindexing by desired comparisons,
at the cost of enlarging the array index type, the defects are
themselves projections of a single near fleet point, in the kernel
of the map to the abelian variety.

Nearness implies its coordinate vector is divisible by w, bounding
the defect at depth ≥3j/4. But d on such vectors through depth j
is the diagonal D. Going one step in precision gives depth j for
the defect, as needed for coherence.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture

open La Depth Crystal OAI.NumberTheory.Transcendence ModPower Filter

variable {p : ℕ} [Fact p.Prime] (P : Picture p)
  {I : Type}

lemma rearray {q : P.Harbor} (h : q ∈ P.safe)
    (d : I → ℕ) (a : I → P.Place) (b : I → Bool) (le : ∀ i, d i ≤ P.wing (a i)) :
    ∃ y ∈ (spring p P.v d).near P.c, ∀ i,
      P.c.adv (peak p P.v i) y =
        P.c.adv (twist p P.v (b i)) (P.setOut q (a i)) := by
  obtain ⟨g,e,k⟩ := spring_reindex p P.v a b _ _ le
  refine ⟨_, (spring p P.v _).near_adv _ _ g e h, fun i => ?_⟩
  rw [P.c.adv_adv,k,setOut,P.c.adv_adv]

def diff (s : P.Tray) (a b c : P.Place) (t : Bool) :=
  P.c.adv (twist p P.v t) (s a) - s b - s c

structure Test (s : P.Tray) where
  a : P.Place
  b : P.Place
  c : P.Place
  le : b.j ≤ a.j
  eq : c.j = b.j
  t : Bool
  ok : P.c.src P.X (P.diff s a b c t) = 0

lemma diff_fleet {q : P.Harbor} (h : q ∈ P.safe) :
    let s := P.setOut q
    let d (i : P.Test s) := P.wing i.b
    ∃ x : P.m.Idx → Fleet p (P.Test s),
      (∀ k, big p d ∣ x k) ∧
      ∀ i : P.Test s,
        P.c.ins P.X.s (Fleet.out p i ∘ x) = P.diff s i.a i.b i.c i.t := by
  intro s d
  obtain ⟨a,ma,ha⟩ := P.rearray h d Test.a Test.t (fun i => Nat.sub_le_sub_right i.le _)
  obtain ⟨b,mb,hb⟩ := P.rearray h d Test.b (fun _ => false) (fun _ => le_rfl)
  obtain ⟨c,mc,hc⟩ := P.rearray h d Test.c (fun _ => false)
    (fun i => Nat.sub_le_sub_right i.eq.ge _)
  have e (i : P.Test s) : P.c.adv (peak p P.v i) (a-b-c) = P.diff s i.a i.b i.c i.t := by
    have step (x) : P.c.adv (twist p P.v false) x = x := (P.c.locLaw P.X).map_id _
    rw [map_sub,map_sub,ha,hb,hc,step,step]
    rfl
  have src := P.c.src_joint (a-b-c) (peak p P.v) jointK
    (fun i => by rw [e]; exact i.ok)
  obtain ⟨x,hx,h⟩ := (spring p P.v d).near_kernel P.c (sub_mem (sub_mem ma mb) mc) src
  exact ⟨x,h,fun i => ((P.c.adv_ins (peak p P.v i) _).symm.trans (by rw [hx,e]))⟩

lemma qmk_diff (s : P.Tray) (a b c : P.Place) (t : Bool) (n : ℕ) :
    P.c.qmk P.X n (P.diff s a b c t) =
      P.send t n (P.go s n a) - P.go s n b - P.go s n c := by
  rw [diff,map_sub,map_sub]
  rfl

lemma coherent {q : P.Harbor} (h : q ∈ P.safe)
    (fid : ∀ᶠ t in fast, P.Fidelity (P.setOut q) t.pos t.j) :
    ∀ᶠ t in fast, P.Coherent (P.setOut q) t.n t.j := by
  let s := P.setOut q
  obtain ⟨x,hx,eq⟩ := P.diff_fleet h
  have est := eventually_all.mpr (fun k => first_order (hx k) P.r)
  filter_upwards [fast_more (fast_later fid),fast_more est,fast_more (insertion P.v P.c)]
    with r F E D a b c le eb ec t
  rw [← qmk_diff]
  intro _ h₀
  let i : P.Test s := ⟨a,b,c,eb ▸ le,ec.trans eb.symm,t,h₀⟩
  let y := Fleet.out p i ∘ x
  have e (n) : P.ins n (vmk p n y) = P.c.qmk P.X n (P.diff s a b c t) :=
    (P.c.insBar_vmk _ _ _).trans (congrArg _ (eq i))
  have sloppy : vmk p (r.n+1) y ∈ P.strip (r.n+1) (3*r.j/4) :=
    (band_vmk y).mpr fun k => E k i (by change r.j ≤ b.j-P.r+P.r; omega)
  have dy : P.d _ (P.ins _ (vmk p (r.n+1) y)) ∈ P.strip (r.n+1) r.j := by
    rw [e,qmk_diff,map_sub,map_sub]
    exact sub_mem (sub_mem (P.d_send t _ (band_le le (F _ le a rfl).d_mem))
      (F _ le_rfl b eb).d_mem) (F _ le_rfl c ec).d_mem
  exact ⟨_,D.correct sloppy (Nat.le_succ _) dy,e _⟩

lemma tray_exists :
    ∃ s : P.Tray, P.Accurate s ∧
      (∀ᶠ t in fast, P.Fidelity s t.pos t.j ∧ P.Coherent s t.n t.j) := by
  obtain ⟨q,h,a,f⟩ := P.launch
  exact ⟨_,a,f.and (P.coherent h f)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture
