module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.SpotKum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Residual

/-!
# DL residue argument
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

variable {q : Nat.Primes} {m n : ℕ}

namespace ProbeField

variable {K : Subfield (Crest q)} {t a y : Crest q}

lemma pure_mem (hm : ¬ q.val ∣ m) {z : Crest q}
    (hz : z^m ∈ K) (hn : z^(q.val^n) ∈ K) : z ∈ K := by
  by_cases h : z = 0
  · exact h.symm ▸ zero_mem _
  obtain ⟨c,d,e⟩ := ((q.property.coprime_iff_not_dvd.mpr hm).pow_left n).isCoprime
  rw [← zpow_one z,← e,zpow_add₀ h,mul_comm c,mul_comm d,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
  exact mul_mem (K.zpow_mem hn _) (K.zpow_mem hz _)

abbrev sand (t : Crest q) := line (kq q) t

lemma constant_sand (nt : ¬ Transcendental (kq q) t) :
    sand t = (algebraMap (kq q) (Crest q)).fieldRange := by
  rw [trans_iff] at nt
  push Not at nt
  obtain ⟨a,rfl⟩ := nt
  exact le_antisymm (line.le (fun _ => ⟨_,rfl⟩) ⟨_,rfl⟩) (by rintro _ ⟨_,rfl⟩; exact line.const _ _)

lemma modest_sand (t : Crest q) : Modest (sand t) := by
  by_cases ht : Transcendental (kq q) t
  · exact RF.modest ht (modest_kq q)
  rw [constant_sand ht]
  exact (modest_kq q).range _

def Dry (t x : Crest q) : Prop := ∀ σ, Fixes (sand t) σ → σ x = x

lemma sand_stretch (ha : Dry t a) (hy : Dry t y) :
    ∃ u, a ∈ sand u ∧ y ∈ sand u ∧ t ∈ sand u ∧
      ∃ n : ℕ, ∀ z ∈ sand u, z^(q.val^n) ∈ sand t := by
  classical
  obtain ⟨n,h⟩ := Ambient.fixed_finset (modest_sand t) q.val {a,y} id (by
    intro σ hσ x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha σ hσ
    · exact hy σ hσ)
  let F := iterateFrobeniusEquiv (Crest q) q.val n
  let u := F.symm t
  have fu := F.apply_symm_apply t
  have const (c : kq q) : F.symm (algebraMap _ _ c) ∈ sand u := by
    obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos q.property.pos n)
    rw [map_pow,← iterateFrobeniusEquiv_def,F.symm_apply_apply]
    exact line.const _ _
  have back {x} (hx : F x ∈ sand t) : x ∈ sand u :=
    F.symm_apply_apply x ▸ line.maps F.symm.toRingHom const (line.self _ _) hx
  refine ⟨u,back (h _ (by simp)),back (h _ (by simp)),back (pow_mem (line.self _ _) _),n,?_⟩
  exact fun _ hx => line.maps F.toRingHom (fun _ => pow_mem (line.const _ _) _) (by
    rw [show F.toRingHom u = t from fu]
    exact line.self _ _) hx

/-- test supplies invariant roots in Laurent embeddings. -/
lemma sand_root (hm : ¬ q.val ∣ m) (ha : Transcendental (kq q) a)
    (da : Dry t a) (dy : Dry t y) (ky : y ∈ K) (le : sand t ≤ K)
    (test : ∀ j : Surf q →ₐ[kq q] Crest q, a ∈ Set.range j → t ∈ Set.range j →
      ∃ z, z^m = y ∧ ∀ σ, Fixes j.toRingHom.fieldRange σ → σ z = z) :
    ∃ z ∈ K, z^m = y := by
  obtain ⟨u,ua,uy,ut,n,un⟩ := sand_stretch da dy
  have hu : Transcendental (kq q) u := by
    by_contra nt
    rw [constant_sand nt] at ua
    obtain ⟨b,rfl⟩ := ua
    exact trans_iff.mp ha b rfl
  obtain ⟨r,hr⟩ := RF.of_mem hu uy
  suffices ∃ b, b^m = r by
    obtain ⟨b,rfl⟩ := this
    rw [map_pow] at hr
    exact ⟨_,pure_mem hm (hr.symm ▸ ky) (le (un _ (RF.mem _ b))),hr⟩
  refine RF.pow_order r (prime_pos hm) (fun f => ?_)
  obtain ⟨g,eg⟩ := Ambient.extend (modest_kq q).rat (modest_kq q).laur f.toRingHom
    (RF.eval hu).toRingHom
  let j : Surf q →ₐ[kq q] Crest q :=
    { g with
      commutes' := fun b => by
        change g _ = _
        rw [← f.commutes]
        exact (eg _).trans ((RF.eval hu).commutes b) }
  have inc {x} (hx : x ∈ sand u) : x ∈ Set.range j :=
    let ⟨v,e⟩ := RF.of_mem hu hx
    ⟨_,(eg v).trans e⟩
  obtain ⟨z,hz,fz⟩ := test j (inc ua) (inc ut)
  obtain ⟨_,hn⟩ := Ambient.fixed_pow (E := j.toRingHom.fieldRange)
    ((modest_kq q).laur.range j) q.val fz
  obtain ⟨w,rfl⟩ : z ∈ Set.range j := pure_mem hm (hz.symm ▸ inc uy) hn
  have e : f r = w^m := j.injective (by rw [map_pow]; exact (eg r).trans (hr.trans hz.symm))
  rw [e,HahnSeries.order_pow,nsmul_eq_mul]
  exact dvd_mul_right ..

end ProbeField

open Finset

lemma periodic_prod {M : Type*} [CommMonoid M] (f : ℕ → M)
    (per : Function.Periodic f n) (l : ℕ) :
    ∏ i ∈ range n, f (l+i) = ∏ i ∈ range n, f i := by
  cases n with
  | zero => simp
  | succ n =>
    induction l with
    | zero => simp
    | succ l ih =>
      rw [← ih,prod_range_succ,prod_range_succ',add_zero,
        show l+1+n = l+(n+1) by omega,per l]
      exact congrArg (· * f l) (prod_congr rfl fun _ _ => congrArg f (by omega))

variable {L : Type} [CommRing L] [Algebra ℂ L] {s : L} {p : Projects s}

namespace Projects

structure Tail (_p : Projects s) (q : Nat.Primes) where
  n : ℕ
  σ : Gq q
  g : L ≃+* L
  hi : σ ∈ Iq q
  above : Above σ g
  fix : g s = s
  v : Widget q L
  hv : v.Gauss s
  prox : v.Prox (g^n) id
  t : Res v.K
  j : Res v.K →ₐ[kq q] Crest q
  orbit : ∀ r : Res v.K →ₐ[kq q] Crest q, r t = j t →
    ∃ i : ℕ, ∀ a, r (red (v.pt a)) = j (red (v.pt ((g^i) a)))

namespace Tail

variable (T : p.Tail q)

lemma op (i : ℕ) : Above (T.σ^i) (T.g^i) := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero]
    exact (above_one q).mpr (fun _ => rfl)
  | succ i h =>
    rw [pow_succ,pow_succ]
    exact h.comp T.above

lemma fixed (i : ℕ) : (T.g^i) s = s := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i h =>
    rw [pow_succ]
    exact (congrArg (T.g^i) T.fix).trans h

def roll (i) (x : L) := T.j (red (T.v.pt ((T.g^i) x)))

def start := T.j (red (T.v.pt s))

lemma roll_s (i : ℕ) : T.roll i s = T.start := by rw [roll,T.fixed]; rfl

lemma transc : Transcendental (kq q) T.start :=
  RF.trans_map _ T.hv.fresh.res

lemma per (i) (x) : T.roll (i + T.n) x = T.roll i x := by
  rw [roll,add_comm,pow_add]
  exact congrArg T.j (T.prox.red_pt ((T.g ^ i) x))

lemma cycle {τ} (h : Fixes (sand (T.j T.t)) τ) :
    ∃ l, ∀ i x, τ (T.roll i x) = T.roll (l+i) x := by
  let f : Crest q →ₐ[kq q] Crest q :=
    { τ.toRingHom with commutes' := fun a => h _ (line.const _ _) }
  obtain ⟨l,e⟩ := T.orbit (f.comp T.j) (h _ (line.self _ _))
  exact ⟨l,fun i x => by rw [roll,roll,pow_add]; exact e _⟩

lemma start_dry : Dry (T.j T.t) T.start := by
  intro τ h
  obtain ⟨l,e⟩ := T.cycle h
  simpa only [roll_s] using e 0 s

def sweepProd (f : L) := ∏ i ∈ range T.n, T.roll i f

lemma sweep_dry (f) : Dry (T.j T.t) (T.sweepProd f) := by
  intro τ h
  obtain ⟨l,e⟩ := T.cycle h
  simp only [sweepProd,map_prod,e]
  exact periodic_prod (fun i => T.roll i f) (fun i => T.per i f) l

lemma probe {k : Spot q} {β : Crest q ≃ₐ[kq q] Crest q}
    (start : β (red k.edgeBase) = T.start) (i : ℕ) :
    ∃ P : p.Point k, ∀ x, β (red (P x)) = T.roll i x := by
  obtain ⟨P,h⟩ := p.realize T.hv (β.symm.toAlgHom.comp T.j)
    (β.symm_apply_eq.mpr start.symm) (pow_mem T.hi i) (T.op i) (T.fixed i)
  exact ⟨P,fun x => (congrArg β (h x)).trans (β.apply_symm_apply _)⟩

variable {f : L}

lemma rooted (hm : ¬ q.val ∣ m) (hf : p.Normal q f)
    (hs : ∀ k : Spot q, ∀ P : p.Point k, Sound (B q) P m f) :
    ∃ z ∈ T.j.toRingHom.fieldRange, z^m = T.sweepProd f := by
  apply sand_root hm T.transc T.start_dry (T.sweep_dry f)
  · exact prod_mem fun _ _ => ⟨_,rfl⟩
  · exact line.le (fun _ => ⟨_,T.j.commutes _⟩) ⟨_,rfl⟩
  intro j ja jt
  obtain ⟨k,β,eb,b⟩ := Spot.through j T.transc ja
  obtain ⟨u,hu,he⟩ := Sound.over (hs k)
  have le (P) : ‖u P‖ ≤ 1 := by
    apply le_of_eq
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (prime_pos hm).ne').mp
    rw [← norm_pow,he,one_pow,hf.norm]
  obtain ⟨J,w,r,a,e⟩ := hu.simple le
  let Y i := ∑ l ∈ w, β (wash (r l)) * T.roll i (a l)
  refine ⟨∏ i ∈ range T.n, Y i, ?_, fun τ h => ?_⟩
  · rw [← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨P,h⟩ := T.probe eb i
    rw [← h,← he,((red_self (le P)).pow m).eq,map_pow,e,map_sum]
    exact congrArg (· ^ m) (sum_congr rfl fun _ _ => by rw [map_mul,h])
  · obtain ⟨l,c⟩ := T.cycle (h.mono (line.le (fun _ => ⟨_,j.commutes _⟩) jt))
    have per : Function.Periodic Y T.n := by
      intro i
      simp only [Y,T.per]
    have shift (i) : τ (Y i) = Y (l+i) := by
      simp only [Y,map_sum,map_mul,c]
      exact sum_congr rfl fun _ _ => by rw [h _ (b _)]
    simp only [map_prod,shift]
    exact periodic_prod Y per l

lemma silent {x : Kum m L} (hm : ¬ q.val ∣ m)
    (hf : p.Normal q f) (hr : x.Rep f)
    (hs : ∀ k : Spot q, ∀ P : p.Point k, Sound (B q) P m f) :
    T.v.Silent (∑ i ∈ range T.n, Kum.map (T.g^i) x) := by
  apply (T.v.silent_rep (.sum fun _ _ => hr.map _)).mpr
  rw [map_prod]
  have := p.artin
  let y (i : ℕ) := T.v.pt ((T.g^i) f)
  have ny (i) : ‖y i‖ = 1 := by
    unfold y
    rw [T.v.norm_pt]
    exact hf (T.v.twist (T.op i)) (by rw [Widget.gauss_twist,T.fixed]; exact T.hv)
  obtain ⟨_,⟨z,rfl⟩,e⟩ := T.rooted hm hf hs
  have ez : z^m = ∏ i ∈ range T.n, red (y i) := by
    apply T.j.injective
    rw [map_pow,map_prod]
    exact e
  have r : Red (∏ i ∈ range T.n, y i) (z^m) := by
    rw [ez]
    exact Red.prod fun i _ => red_self (ny i).le
  have nz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (prime_pos hm).ne'] at ez
    exact (prod_ne_zero_iff.mpr fun _ _ => red_ne.mpr (ny _)) ez.symm
  obtain ⟨_,_,he⟩ := r.root (tame_res _ hm) nz
  exact ⟨_,he⟩

end Tail
end Projects
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
