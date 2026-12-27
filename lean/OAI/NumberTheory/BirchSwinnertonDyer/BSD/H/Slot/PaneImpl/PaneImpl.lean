module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Radix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Slice.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Cell conditions for the local tests (S1)
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

open Slice Filter NumberField Real
open scoped Classical

namespace PaneImpl

variable {σ : Scale} {F : Level} {A : Plan σ F} {L : Lens A} {t : Tariff}
  {c d : Coords σ} {v : FPlace F} {D u w : ℝ}

def copy (F : Level) (x : Qbar) : 𝓞 F :=
  if h : ∃ y : 𝓞 F, (y:Qbar) = x then h.choose else 0

def grid (F : Level) (M : Mat c d) : Mat c d (𝓞 F) :=
  fun n => (M n).map (copy F)

lemma grid_spec {M : Mat c d} (h : Allowed σ F u M) :
    ∀ᶠ n in σ.f, ∀ i j, (grid F M n i j : Qbar) = M n i j := by
  filter_upwards [h.bound.mem,h.entire] with n hn he
  intro i j
  have e : ∃ y : 𝓞 F, (y:Qbar) = M n i j :=
    ⟨⟨⟨_,hn (i,j)⟩, (isIntegral_algebraMap_iff (A := F) (B := Qbar)).mp (he i j)⟩,rfl⟩
  rw [grid,Matrix.map_apply,copy,_root_.dite_eq_left e]
  exact e.choose_spec

/-! ## Deriving rows -/

def dot {R S C : Type*} [CommRing R] [CommRing S] [Fintype C]
    (f : R →+* S) (x : C → S) (y : C → R) : S :=
  ∑ k, f (y k) * x k

lemma mix {R S T C ι : Type*} [CommRing R] [CommRing S] [CommRing T] [Fintype C] [Fintype ι]
    (f : R →+* S) (g : R →+* T) (hg : Function.Injective g) (x : C → S)
    (t : C → R) (s : ι → C → R) (z : ι → T) (b : R) (y : ι → R)
    (ht : ∀ k, g (t k) = ∑ i, z i * g (s i k)) (hz : ∀ i, g b * z i = g (y i)) :
    f b * dot f x t = ∑ i, f (y i) * dot f x (s i) := by
  have e (k) : b * t k = ∑ i, y i * s i k := by
    apply hg
    rw [map_mul,ht,Finset.mul_sum,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [← mul_assoc,hz,map_mul]
  simp only [dot,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [← mul_assoc,← map_mul,e,map_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul,mul_assoc]

section
variable (σ) (a : Route) (ok : a.tint.Good F) (b : Shade F)
  (lands : Lands a b) (hv : InPart v a.sec) (B : FreqBox)
include ok lands hv
lemma force (hD : 0 ≤ D) {C ι : Type} [Fintype C] [Fintype ι] (n : ℕ) {r h ε : ℝ}
    (hr : 0 < r) (he : logPeriod v.p ≤ σ.k n * ε) (x : C → RingV v)
    (t : C → 𝓞 F) (s : ι → C → 𝓞 F) (z : ι → Qbar) (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hh : 0 < h)
    (ht : ∀ k, (t k : Qbar) = ∑ i, z i * (s i k : Qbar))
    (hz : ∀ i, z i ∈ F.toIntermediateField ∧ ∀ w, Belongs w a.target →
      w.abs (z i) ≤ 1 ∧ (d i < h → w.abs (z i) ≤ exp (-(σ.k n : ℝ) *
        (D / exp B.x + (h - d i) * logPeriod a.prime + ε)))) :
    let f := Twist.inc (K := (F : Type)) (Ink v.p)
    (∀ i (hi : 0 < d i), dot f x (s i) ∈ ideal σ v D (B.resize (d i) hi) b n r) →
      dot f x t ∈ ideal σ v D (B.resize h hh) b n r := by
  intro f hs
  let m i := drop σ v D n B.x (d i) h
  obtain ⟨c,y,hc,hy⟩ := clear_target ok lands hv m z (fun i => (hz i).1) (by
    intro i w hw
    obtain ⟨h1,h2⟩ := (hz i).2 _ hw
    unfold m Slice.drop
    split
    next hi =>
      rw [← show v.p = a.prime from hv.prime] at h2
      exact (h2 hi).trans (inv_pow_bound σ v.p n (add_nonneg (by positivity)
        (mul_nonneg (by simpa using hi.le) (logPeriod_pos _).le)) he)
    · rwa [pow_zero])
  let g := (algebraMap F Qbar).comp (algebraMap (𝓞 F) F)
  have hg : Function.Injective g := fun _ _ e => Subtype.ext (Subtype.ext e)
  refine ideal_cancel σ v D n hc.ge ?_
  rw [mix f g hg x t s z _ (fun i => (v.p : 𝓞 F)^m i * y i) ht hy]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [map_mul,map_pow,map_natCast,mul_assoc,mul_left_comm]
  exact Ideal.mul_mem_left _ _ (pay σ v D n (hd i) hh hr (hs i))
end

def task (B : FreqBox) (s : Shade F) (T : Sheet c) (h : 0 < T.h) : Beam F c :=
  ⟨B.resize _ h,s,T.d,T.w,T.M,grid F T.M⟩

lemma task_ok (B : FreqBox) (s : Shade F) (T : Sheet c) (h : 0 < T.h) (ok : T.OK F u) :
    (task B s T h).ok u :=
  ⟨ok.1,ok.2.1,grid_spec ok.2.1⟩

lemma row_task (B : FreqBox) (s : Shade F) (T : Sheet c) (h : 0 < T.h) :
    L.row v D u B s T = (task B s T h).pull L v D u := by
  rw [Lens.row,_root_.dite_eq_left h]; rfl

lemma row_le (H : Ready L t (prism σ)) (hD : 0 ≤ D) (a : Route) (ok : a.tint.Good F)
    (b : Shade F) (lands : Lands a b)
    (hv : InPart v a.sec) (hu : 0 ≤ u) (B) {ι : Type} [Fintype ι] (T : ι → Sheet c) (U : Sheet c)
    (hT : ∀ i, (T i).OK F u) (hU : U.OK F u) (test : Derive F a D B T U) :
    (⨅ i, L.row v D u B b (T i)) ≤
      L.row v D u B b U := by
  by_cases hh : 0 < U.h
  swap
  · rw [Lens.row,_root_.dite_eq_right hh]
    exact le_top
  rw [row_task _ _ _ hh]
  let J := {i // 0 < (T i).h}
  refine le_trans ?_ (H.horn v D hD c u hu J
    (fun j => task B b (T j.1) j.2) _ (fun _ => task_ok _ _ _ _ (hT _))
    (task_ok _ _ _ _ hU) ?_)
  · exact le_iInf fun j => (iInf_le _ j.1).trans_eq (row_task _ _ _ j.2)
  obtain ⟨ε,hε,test⟩ := test
  filter_upwards [test, grid_spec hU.2.1,
    eventually_all.mpr (fun i => grid_spec (hT i).2.1),
    eventually_rounds σ hε (logPeriod v.p)] with n hn hU' hT' he
  intro r hr x hx k
  obtain ⟨z,hz,hz'⟩ := hn k
  refine force σ a ok b lands hv B hD (ι := Σ i, (T i).d n) n (belt_pos _ hr) he x (grid F U.M n k)
    (fun i => grid F (T i.1).M n i.2) (fun i => z i.1 i.2) (fun i => (T i.1).h)
    (fun _ => (hT _).2.2) hh (fun l => ?_) (fun i => hz' _ _) (fun i hi => hx ⟨i.1,hi⟩ i.2)
  simp_rw [hU',hT']
  rw [Fintype.sum_sigma,hz]

/-! ## Other Horn rules -/

def plain (c : Coords σ) (w : ℝ) (B : FreqBox) (s : Shade F) : Beam F c :=
  ⟨B,s,c,w,1,1⟩

lemma plain_ok (c : Coords σ) (hw : u ≤ w) (B) (s : Shade F) :
    (plain c w B s).ok u := by
  refine ⟨hw,allowed_one F c hw,Eventually.of_forall fun n i j => ?_⟩
  change c n at i
  simp only [plain, Pi.one_apply, Matrix.one_apply]
  split <;> rfl

lemma plain_pull (B s) : (plain c u B s).pull L v D u = L.eval v D c u B s := by
  change (A.loc v D).pull (widen F c u u) (L.eval v D c u B s) = _
  simp [widen_id,H2.Cabinet.pull]

lemma plain_mem (B) (s : Shade F) (n) (r) (x : c n → RingV v) :
    (plain c w B s).mem (prism σ v) D n r x ↔ ∀ i, x i ∈ ideal σ v D B s n r := by
  change (∀ i, ((1 : Matrix (c n) (c n) (𝓞 F)).map (Twist.inc (Ink v.p))).mulVec x i ∈
    ideal σ v D B s n r) ↔ _
  rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]

section
variable (H : Ready L t (prism σ)) (hD : 0 ≤ D) (hu : 0 ≤ u)
include H hD hu

lemma unary (a b : Beam F c) (ha : a.ok u) (hb : b.ok u)
    (h : ∀ n r, 0 < r → ∀ x, a.mem (prism σ v) D n r x → b.mem (prism σ v) D n r x) :
    a.pull L v D u ≤ b.pull L v D u :=
  (le_iInf fun _ => le_rfl).trans (H.horn v D hD c u hu Unit (fun _ => a) b (fun _ => ha) hb
    (Eventually.of_forall fun n r hr x hx => h n r (belt_pos _ hr) x (hx ())))

lemma eval_le {B C s b}
    (h : ∀ n r, 0 < r → ideal σ v D B s n r ≤ ideal σ v D C b n r) :
    L.eval v D c u B s ≤ L.eval v D c u C b := by
  rw [← plain_pull,← plain_pull]
  refine unary H hD hu _ _ (plain_ok _ le_rfl ..) (plain_ok _ le_rfl ..) (fun n r hr x => ?_)
  rw [plain_mem,plain_mem]
  exact fun hx i => h n r hr (hx i)

lemma through (hw : u ≤ w) {M : Mat c d} (hM : Allowed σ F (w-u) M) (B s) :
    L.eval v D c u B s ≤ (A.loc v D).pull (feed F u w M) (L.eval v D d w B s) := by
  rw [← plain_pull]
  refine unary H hD hu _ ⟨B,s,d,w,M,grid F M⟩ (plain_ok _ le_rfl ..)
    ⟨hw,hM,grid_spec hM⟩ (fun n r hr x => ?_)
  rw [plain_mem]
  exact fun hx i => Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hx j)

lemma back (a : Beam F c) (ha : a.ok u) (B s)
    (h : ∀ n r, 0 < r → ∀ x : c n → RingV v, a.mem (prism σ v) D n r x →
      ∀ i, x i ∈ ideal σ v D B s n r) :
    a.pull L v D u ≤ L.eval v D c u B s := by
  rw [← plain_pull]
  exact unary H hD hu _ _ ha (plain_ok c le_rfl B s)
    (fun n r hr x hx => (plain_mem ..).mpr (h n r hr x hx))

lemma through_widen (hw : u ≤ w) (B s) :
    (A.loc v D).pull (widen F c u w) (L.eval v D c w B s) = L.eval v D c u B s := by
  refine le_antisymm ?_ (through H hD hu hw (allowed_one F c hw) B s)
  exact back H hD hu (plain c w B s) (plain_ok c hw B s) B s
    (fun _ _ _ _ => (plain_mem ..).mp)

lemma reflects (hw : u ≤ w) (B s) {q} (hq : q ≠ v.p) :
    (A.loc v D).pull (radix F c q u w) (L.eval v D c w B s) = L.eval v D c u B s := by
  have hM := allowed_radMap F c q (sub_nonneg.mpr hw)
  refine le_antisymm ?_ (through H hD hu hw hM B s)
  refine back H hD hu ⟨B,s,c,w,_,_⟩ ⟨hw,hM,Eventually.of_forall (radInt_spec F c q)⟩ B s ?_
  intro n r hr x hx i
  have hi : ((radInt F c q (w-u) n).map (Twist.inc (Ink v.p))).mulVec x i ∈
      ideal σ v D B s n r := hx i
  rw [radInt_vec] at hi
  have e : 1 ≤ v.abs (s.τ ((q ^ expo σ q (w-u) n : 𝓞 s.K) : s.K)) := by
    change 1 ≤ v.abs (s.τ ((q:s.K)^_))
    rw [map_pow s.τ,map_natCast s.τ,map_pow,abs_other _ hq,one_pow]
  exact ideal_cancel σ v D n e (by rwa [map_pow,map_natCast,map_pow,map_natCast])

lemma joint {ι : Type} (I : Finset ι) (B : ι → FreqBox) (s : ι → Shade F)
    (sep : Independent v.p I B s) (act : ∀ i ∈ I, (B i).Active v.p u) :
    codim (⨅ i ∈ I, L.eval v D c u (B i) (s i)) = D * ∑ i ∈ I, (s i).units c * (B i).μ := by
  obtain ⟨⟨x,hx⟩,hp⟩ := sep
  rw [iInf_subtype',← I.sum_attach]
  exact H.chinese v D hD c u hu I (fun i => B i) (fun i => s i) (fun i => act _ i.2)
    fun n r hr i j hij => ideal_coprime σ v D n (belt_pos _ hr) (hx _ i.2) (hx _ j.2)
      (hp i.2 j.2 (hij ∘ Subtype.ext))
end

theorem harbor (H : Ready L t (prism σ)) : Nonempty (Harbor A t) :=
  ⟨{ toLens := L
     lenPres := H.lenPres
     native := H.native
     savings := H.savings
     reflects := fun _ _ hD _ B s _ _ hu hw _ hq => reflects H hD hu hw B s hq
     through := fun _ _ hD _ _ _ _ hu hw _ hM => through H hD hu hw hM
     through_widen := fun _ _ hD _ _ _ hu hw => through_widen H hD hu hw
     anti := fun v _ hD _ _ hu _ _ he s => eval_le H hD hu
       (fun n _ hr => ideal_anti σ v _ n hr he s)
     le_single := fun v _ hD _ _ hu _ s _ hg => eval_le H hD hu
       (fun n _ _ => ideal_single σ v _ n s hg)
     row_le := fun _ _ hD a ok b lands hv _ hu B _ => row_le H hD a ok b lands hv hu B
     cross := fun v _ hD a ok hv hr _ _ hu i _ _ band _ dur =>
       eval_le H hD hu fun n _ he => ideal_cross σ v _ n he a ok hv hr i
         ((show v.p = a.prime from hv.prime) ▸ band)
         ((show v.p = a.prime from hv.prime) ▸ dur)
     joint := fun _ _ hD _ _ hu _ => joint H hD hu }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.PaneImpl
