module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Loop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio.API

/-! # The sensor ratio test for the return loop -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat BSD.Bound Log Filter

variable {α β I : Type} {b : Budget α}


namespace Swoop

open Real

lemma span (f : Swoop) (z z') (hz : 0 < f.E.val z) (hz' : 0 < f.E.val z') :
    |z.t - z'.t| < log f.p := by
  obtain ⟨_,_⟩ := f.time_E z hz
  obtain ⟨_,_⟩ := f.time_E z' hz'
  rw [abs_lt]
  constructor <;> linarith [half_p f.p]

lemma near (f : Swoop) (z z') (hz : 0 < f.E.val z) (hz' : 0 < f.G.val z') :
    |z'.t - z.t - f.n * log f.p| < log f.p := by
  obtain ⟨_,_⟩ := f.time_E z hz
  obtain ⟨_,_⟩ := f.time_G z' hz'
  change |z'.t - z.t - f.delay| < _
  rw [abs_lt]
  constructor <;> linarith [half_p f.p]
end Swoop


section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Preadditive C]
variable {d e f : T} {X Y Z : T ⥤ C}

private lemma reach (r : Sat X Y d) (s : Sat Y Z e) (t : Sat Z X f)
    {n : ℕ} (h : 0 ≤ d+e+f)
    (eq : (r.comp s).comp t = n • (Sat.id _).relax h)
    {a c} (le : a ≤ c) (ha : a+d ≤ a) (hc : a+(e+f) ≤ c) :
    r.app a a ha ≫ (s.comp t).app a c hc = n • X.map (homOfLE le) := by
  have ht : (a+e)+f ≤ c := by rwa [add_assoc]
  have hm : a + (d+e) ≤ a+e := by simpa [← add_assoc] using ha
  have hend : a + (d+e+f) ≤ c := by
    rw [← add_assoc]; exact (add_le_add_left hm _).trans ht
  have k := congrArg (fun z => z.app a c hend) eq
  rw [Sat.comp_app _ _ hm ht,Sat.comp_app _ _ ha le_rfl,Category.assoc,
    Sat.nsmul_app,Sat.relax_app,Sat.id_app] at k
  rwa [Sat.comp_app _ _ le_rfl ht]
end

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}

private def Back {ℓ : Nat.Primes} (S : Sense R ℓ I) (ps : List (Cut (STw ℓ I)))
    {x y} (r : WOp x y) (b : WOp y x) (t : ℤ) :=
  r.Admits S ps → b.Admits S ps →
  ∀ a c (le : a ≤ c) (ha : a + STw.ofTT ℓ r.cost ≤ a) (hc : a + STw.ofTT ℓ b.cost ≤ c),
    (r.eval S ps).Γ.app a a ha ≫ (b.eval S ps).Γ.app a c hc =
      t • (Γ (S.slot x ps)).map (homOfLE le)

namespace Swoop

open Ratio

private abbrev out (f : Swoop) (x y : I) (w : Wrd I) :=
  hop w y x f.H f.d (revCut f.E) false (Real.exp f.d • Pole.H)
private abbrev inn (f : Swoop) (x y : I) (w : Wrd I) :=
  hop w x y f.c f.H f.G true (Real.exp f.c • Pole.H)

variable (f : Swoop)
variable {ℓ : Nat.Primes} {S : Sense R ℓ I} {ps : List (Cut (STw ℓ I))}
variable {x y : I} {w : Wrd I}

omit [Finite I] [LinearOrder I] in
private lemma cost :
    0 ≤ STw.ofTT ℓ (rise w x f.c f.d).cost + STw.ofTT ℓ (f.out x y w).cost +
      STw.ofTT ℓ (f.inn x y w).cost := by
  simp [out,inn,rise,hop]
  exact add_nonneg (map_nonneg _ (map_nonneg _ f.pays_E.nonneg)) (map_nonneg _ (map_nonneg _ f.pays_G.nonneg))

open scoped Cut

private lemma ratio (ne : f.p ≠ ℓ)
    (hp : S.Killed ps (STw.ordPin ℓ x (WKey.duration (.finite (ratPlace f.p)) f.a))) :
    Back S ps (rise w x f.c f.d) ((f.out x y w).comp (f.inn x y w)) ((f.p.val : ℤ)^f.n) := by
  intro hr hb a c le ha hc
  rw [WOp.admits_comp] at hb
  have eq := trip ne hp f.span f.near hr hb.1 hb.2 f.cost
  have hc' : a + (STw.ofTT ℓ (f.out x y w).cost + STw.ofTT ℓ (f.inn x y w).cost) ≤ c := by
    simpa using hc
  have e := reach _ _ _ _ eq le ha hc'
  have k := congrArg (sections I _).map e
  rw [Functor.map_comp,Functor.map_nsmul] at k
  rw [WOp.eval_comp,Sat.Γ_app,Sat.Γ_app,Sat.relax_app, ← Nat.cast_pow, natCast_zsmul]
  exact k

end Swoop


section
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T} {S : Station R B D}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (x i)}
variable {qs : List (Cut T)} {d a c : T}

private lemma test_back (hf : S.Has [] 0 f) (hg : S.Has qs d g)
    {le : a ≤ c} {fee : a + d ≤ c} {s : Sonde R b B} {t}
    (eq : Back s.sense (s.cuts D qs) (f s.i) (g s.i) t) :
    hf.actSlot hg.tgt hg.src a s ≫ hg.arrow.app a c fee s =
      t • Scan.up _ _ le s := by
  have r := hf.qslot hg.tgt hg.src
  exact eq (r.admits s) (hg.admits s) _ _ ((s.tw D).monotone le)
    (r.arrow.fee s (add_zero a).le) (hg.arrow.fee s fee)

end

namespace Loop

variable (u : Loop b I)
variable {w : α → Wrd I} (l : Load M b B w)

lemma ratio_impl (s : Sonde R b B) (ne : s.p ≠ u.p.p s.i)
    {a c : OTb b I} (le : a ≤ c) (fee : a + u.fee.val ≤ c) :
    (u.has u.x l).actSlot (u.hasBack l).tgt (u.hasBack l).src a s ≫
        (u.hasBack l).arrow.app a c fee s =
      (u.toll l.light).val s.i • Scan.up _ _ le s := by
  have g := u.hasBack l
  have pin : s.sense.Killed (s.cuts (.ord b I) u.joint)
      (STw.ordPin s.p u.x (WKey.duration (u.p.place s.i) (u.a.atIndex s.i))) := by
    rw [u.sense_joint]
    intro
    exact QSlot.killed _ (by simp)
  apply test_back _ g
  exact (u.pt s.i).ratio (y := u.y) ne.symm pin

end Loop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
