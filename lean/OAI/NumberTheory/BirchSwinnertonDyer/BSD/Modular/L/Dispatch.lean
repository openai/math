module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Short
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Profile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Vectors

/-!
# Dispatch from seed to dock

Specify the course for each launch; lights from visibility or the
typhoon; crossing the necessary jumps.
Here `allFleets` is a shorthand for the transport input, proved
separately. We conclude with the exact lighting condition needed
for patching on the final representation, then use it to get the
short-depth torsion eigensystems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Auto Bridge B Filter
open Nat (Primes)
open scoped Classical

variable {p : Primes} (X : Start p) (ρ : GRep Gℚ ℤ_[p])

def allFleets : Prop := ∀ S (A : Harbor X S), Fleet A

/-- Box, modes and lighting to finish by patching.
The set D specifies the desired Iwahori slots. -/
def Dock (D : Finset Primes) : Prop :=
  ∃ S, (p ∈ S ∧ ∀ q ∉ S, ρ.UnramAt q) ∧
    ∃ (A : Harbor X S) (f : Frame p),
      f.Valid X S ∧ f.shines A ∧ f.opens S ρ.loc ∧
      ∀ q ∈ D, q ∈ S ∧ f.b.K q = iw q

variable {X ρ}

lemma gather (h : X.Launch ρ) (D : Finset Primes) {P : Primes → Prop}
    (hp : ∀ᶠ q in cofinite, P q) :
    ∃ S, (p ∈ S ∧ ∀ q ∉ S, ρ.UnramAt q) ∧
      Nonempty (Harbor X S) ∧ D ⊆ S ∧ ∀ q ∉ S, P q := by
  let Good (q) := ρ.UnramAt q ∧ P q

  have f : {q | ¬ Good q}.Finite := h.finite.and hp
  let S := insert p (insert prime3 (D ∪ f.toFinset))
  have ps : p ∈ S := by simp [S]
  have g q (hq : q ∉ S) : Good q := by
    by_contra hn
    exact hq (by simp [S,hn])
  exact ⟨S, ⟨ps,fun _ hq => (g _ hq).1⟩, exists_harbor X S ps (by simp [S])
    (fun _ hq => h.restore.unram (g _ hq).1), fun q hq => by simp [S,hq],fun _ hq => (g _ hq).2⟩

variable {S : Finset Primes}

/-- Criterion for initial light: ready spark next to a visible
point, with level compatibility. -/
lemma Frame.of_visible (A : Harbor X S) (f : Frame p)
    {K : Level} (hv : X.Visible K ρ) (h : X.Restore ρ)
    (sp : f.readyToLight X S ρ.loc)
    (hin : ∀ q ∈ S, q ≠ p → f.b.K q ≤ K q) (hn : f.b.fresh = none)
    (hp : p ∈ S) (hout : ∀ q ∉ S, K q = ⊤) :
    f.shines A := by
  obtain ⟨F,hF,e⟩ := Spark.real sp h (alongside_extend S ρ)
  obtain ⟨x,hx,ne⟩ := hv F e
  exact A.lit (fun q hq => hout q hq ▸ hx q (ne_of_mem_of_not_mem hp hq).symm)
    ⟨fun q hq e => (hx q e).mono (hin q hq e),by rw [hn]; simp⟩
    (selector hF) ne

lemma dispatch_five (hp : p.val = 5) (fleet : allFleets X)
    {η : GRep Gℚ ℤ_[p]} (hr : X.Launch ρ) (hs : X.Launch η)
    (D : Finset Primes) (hd : ∀ q ∈ D, 5 < q.val)
    (ha : X.Aligned ρ η D)
    (hv : ∃ K : Level, (∀ q ∈ D, iw q ≤ K q) ∧ X.Visible K η) :
    Dock X ρ ∅ := by
  obtain ⟨K,hK,hv⟩ := hv
  obtain ⟨S,hu,⟨A⟩,-,out⟩ := gather hr D K.full
  have d3 : prime3 ∉ D := fun h => (by decide : ¬ 5 < prime3.val) (hd _ h)
  let R : Route X := {
    ρ := η
    launch := hs
    ℓ := fun q => if q ∈ D then iw q else K q ⊓ neat q
    mark := fun _ => by rw [_root_.ite_eq_right d3]; exact inf_le_right }
  have s : (R.frame ∅).shines A := by
    refine Frame.of_visible A _ hv hs.restore ?_ ?_ rfl hu.1 out
    · rw [show η = R.ρ from rfl, ← R.point_empty]
      exact R.readyToLight ..
    · intro q _ _
      rw [Route.frame_K, _root_.ite_eq_right (Finset.notMem_empty _)]
      change (if q ∈ D then _ else _) ≤ _
      split
      next h => exact hK _ h
      next => exact inf_le_left
  let T := S.filter fun q => q ≠ p ∧ home X η q ≠ home X ρ q
  have step (q) (hq : q ∈ T) :
      R.Jump S q ∧ home X ρ q = .ur := by
    obtain ⟨hq,e,ne⟩ := Finset.mem_filter.mp hq
    obtain ⟨d,j,u⟩ := (home_transfer (by omega) hr.restore hs.restore e ha).resolve_left ne
    exact ⟨⟨j,ne_of_mem_of_not_mem d d3,hq,_root_.ite_eq_left d⟩,u⟩
  have t : R.Path S T := fun _ hq => (step _ hq).1
  refine ⟨S,hu,A,R.frame T,t.valid,(Route.round_trip (fleet _ _) t).mpr s,?_,by simp⟩
  intro q hq e
  have he : (R.frame T).c q = home X ρ q := by
    rw [Route.frame_c]
    split
    next h => exact (step q h).2.symm
    next h =>
      by_contra ne
      exact h (Finset.mem_filter.mpr ⟨hq,e,ne⟩)
  rw [he]
  exact (home_cert hr e).2.1

/-- Palette selector suffices when plain slots are at sea level. -/
lemma palette_selector (S : Finset Primes) (f : Frame p)
    (c : ∀ q ∈ S, q ≠ p →
      (f.b.K q = ⊤ ∧ f.c q = .ur) ∨ (¬ X.r.UnramAt q ∧ f.c q = home X ρ q))
    {F} (hF : Selects X F (palette X ρ)) :
    Selector X S f.b f.c F := by
  intro η ho ne q hq e
  rcases c q hq e with ⟨hk,hm⟩ | ⟨hr,hm⟩
  · rw [hm]
    exact ho.spherical e (fun _ hx => hk ▸ hx.fixed q hq e)
  · rw [hm]
    exact palette_home hr (hF η ho.lift ne)

/-- Initial level choices for the p=3 route. Here we choose the
high level at each slot, and require compatibility with x at the
low level. -/
private lemma choose_three {q : Primes} (e : q ≠ p)
    (hr : X.Restore ρ)
    (x : X.H) (hu : X.r.UnramAt q → FixedAt q ⊤ x)
    (hc : Clear X q → hue X q ρ = 2 → FixedAt q (iw q) x) :
    ∃ k,
      (Hill X ρ q → k = iw q) ∧
      (ρ.Multiplicative q → k = iw q) ∧
      (¬ Hill X ρ q → FixedAt q k x ∧ (X.r.UnramAt q → k = ⊤)) := by
  by_cases h : Hill X ρ q
  · exact ⟨_,fun _ => rfl,fun _ => rfl,fun nh => (nh h).elim⟩
  by_cases m : ρ.Multiplicative q
  · obtain ⟨c,a⟩ := (mult_cases hr e m).resolve_left h
    exact ⟨_,fun _ => rfl,fun _ => rfl,fun _ => ⟨hc c a, fun u => (c.ram u).elim⟩⟩
  by_cases u : X.r.UnramAt q
  · exact ⟨⊤,fun j => (h j).elim,fun b => (m b).elim,fun _ => ⟨hu u,fun _ => rfl⟩⟩
  obtain ⟨K,hK⟩ := x.smooth
  exact ⟨K q,fun j => (h j).elim,fun b => (m b).elim,
    fun _ => ⟨hK.here q,fun a => (u a).elim⟩⟩

lemma dispatch_three (hp : p.val = 3) (fleet : allFleets X) (hs : Squall X)
    (hr : X.Launch ρ) (D : Finset Primes) (hd : ∀ q ∈ D, 5 < q.val)
    (hm : ∀ q ∈ D, ρ.Multiplicative q) :
    Dock X ρ D := by
  obtain ⟨x,F,hF,ne,hu,hc⟩ := fair hp hs hr.mild hr.restore
  obtain ⟨S,g,⟨A⟩,d,out⟩ := gather hr D x.smooth.eventually
  choose! k hk using fun q e => choose_three e hr.restore x (hu q e) (hc q)
  have he : prime3 = p := Subtype.ext hp.symm
  let R : Route X := ⟨ρ,hr,k,fun e => (e he).elim⟩
  let T := S.filter (Hill X ρ)
  have t : R.Path S T := by
    intro q h
    obtain ⟨hq,j⟩ := Finset.mem_filter.mp h
    exact ⟨j,by rw [he]; exact j.ne, hq,(hk q j.ne).1 j⟩
  have s : (R.frame T).shines A := by
    refine A.lit out ⟨?_,by simp [Route.frame_fresh]⟩
      (palette_selector S (R.frame T) ?_ hF) ne
    · intro q hq e
      rw [Route.frame_K]
      split
      next h => exact hu _ e (t q h).plain
      next h =>
        exact ((hk q e).2.2 (fun j => h (Finset.mem_filter.mpr ⟨hq,j⟩))).1
    · intro q hq e
      rw [Route.frame_K,Route.frame_c]
      split
      · exact .inl ⟨rfl,rfl⟩
      next h =>
        have a : ¬ Hill X ρ q := fun j => h (Finset.mem_filter.mpr ⟨hq,j⟩)
        by_cases u : X.r.UnramAt q
        · exact .inl ⟨((hk q e).2.2 a).2 u,home_ur e u a⟩
        · exact .inr ⟨u,rfl⟩
  refine ⟨S,g,A,R.frame ∅,(R.start S).valid,(Route.round_trip (fleet _ _) t).mp s,?_,?_⟩
  · rw [show ρ = R.ρ from rfl, ← R.point_empty]; exact R.opens _ _
  · intro q hq
    rw [Route.frame_K,_root_.ite_eq_right (Finset.notMem_empty _)]
    have e : q ≠ p := by rintro rfl; specialize hd _ hq; omega
    exact ⟨d hq,(hk q e).2.1 (hm q hq)⟩


/-! ## Short output -/

variable {q : Primes}

private def EigenZ (X : Start p) (ρ : GRep Gℚ ℤ_[p]) (x : X.H) : Prop :=
  ∀ g, X.t g x = ρ.tr g • x

private lemma eigen_op (x : X.H) (h : EigenZ X ρ x) (F : Expr p Gℚ) :
    F.op X.t x = F.eval ρ.tr • x := by
  induction F with
  | C => rfl
  | X => exact h _
  | add F G i j =>
    rw [Expr.add_def,Expr.op_add,Expr.eval_add,add_smul,← i,← j]; rfl
  | mul F G i j =>
    rw [Expr.mul_def,Expr.op_mul,Expr.eval_mul,end_mul_apply,j,X.hmap_smul,i,
      smul_comm,← mul_smul]

private lemma eigen_scale (x : X.H) (h : EigenZ X ρ x) (c : ℤ_[p]) :
    EigenZ X ρ (c • x) :=
  fun _ => by rw [X.t_smul,h,smul_comm]


/-- Local new projector up to a nonzero scalar. A polynomial selecting
ramification kills the spherical space, hence both traces to old. -/
private lemma project_new (hr : X.Restore ρ) (hne : q ≠ p) (h3 : q ≠ prime3)
    (hm : ¬ ρ.UnramAt q) :
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ x, EigenZ X ρ x → FixedAt q (iw q) x → NewAt q (c • x) := by
  obtain ⟨F,hF,ne⟩ := (spark_ram X hm).real hr (near_extend ρ q)
  have kill : ∀ x, FixedAt q ⊤ x → F.op X.t x = 0 := by
    apply X.packets_at h3 _ (fun x => F.op X.t x = 0) (map_zero _) (fun _ _ a b =>
      by rw [map_add,a,b,add_zero])
    intro η hl x hx he hf u
    have z : F.eval η.tr = 0 := by
      by_contra nz
      exact hF η hl nz (he.spherical hl hx hne hf)
    rw [he.op_test,z,zero_smul]; rfl
  refine ⟨_,ne,fun x he hi => ?_⟩
  have t : LocalComm q (F.op X.t) := fun _ _ => X.op_translate ..
  rw [← eigen_op x he]
  exact ⟨t.fixed hi,by rw [← t.map_trK,kill _ hi.trK],
    by rw [← t.map_weyl,← t.map_trK,kill _ hi.weyl.trK]⟩

private lemma control (hr : X.Restore ρ) (hne : q ≠ p) (h3 : q ≠ prime3)
    (hm : ρ.Multiplicative q) :
    ∃ (σ : ℤ) (k : ℕ), (σ = 1 ∨ σ = -1) ∧ ∀ m ≥ k, ∀ x, EigenZ X ρ x →
      FixedAt q (iw q) x → up q (p.val^m • x) = σ • (p.val^m • x) := by
  obtain ⟨c,hc,hn⟩ := project_new hr hne h3 hm.1
  have tame := (hr.loc q).tame hne (hr.tame_mult hne hm)
  obtain ⟨σ,hs,st⟩ := tame.exists_st hne (hr.cyclo.loc _) (gen X q)
    (hm.2 _ (gen ..).mem) hm.1
  obtain ⟨k,hk⟩ := pow_multiple (mul_ne_zero (cast_add_one_ne q) hc)
  refine ⟨σ,k,sq_eq_one_iff.mp hs,fun m km x he hi => ?_⟩
  obtain ⟨a,ha⟩ := hk.trans (pow_dvd_pow _ km)
  let y := c • x
  have n : NewAt q y := hn x he hi
  have e := (X.t_new hne h3 y n).symm.trans (eigen_scale x he c (Frob q))
  change _ = ρ.tr (Frob q) • y at e
  have tr : ρ.tr (Frob q) = _ := st.trace
  have ey : (q.val+1 : ℤ_[p]) • up q y = σ • ((q.val+1 : ℤ_[p]) • y) := by
    rw [tr,mul_smul,Int.cast_smul_eq_zsmul] at e
    rw [n.up_eq,← e,smul_neg,neg_smul,← Int.cast_smul_eq_zsmul ℤ_[p]]; simp
  have hx : p.val^m • x = a • (q.val+1 : ℤ_[p]) • y := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p],Nat.cast_pow,ha,mul_comm _ a,mul_smul,mul_smul]
  rw [hx,X.hmap_smul,X.hmap_smul,ey,smul_comm a σ]

private lemma adjust_order (x : X.H) (n k : ℕ) (hx : addOrderOf x = p.val^(n+k)) :
    addOrderOf (p.val^k • x) = p.val^n := by
  suffices ∀ a, addOrderOf (p.val^k • x) ∣ a ↔ p.val^n ∣ a from
    Nat.dvd_antisymm ((this _).mpr dvd_rfl) ((this _).mp dvd_rfl)
  intro a
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,
    ← addOrderOf_dvd_iff_nsmul_eq_zero,hx,pow_add,
    mul_dvd_mul_iff_right (pow_ne_zero _ p.2.ne_zero)]


lemma Dock.short {D : Finset Primes}
    (h : Dock X ρ D) (hr : X.Restore ρ)
    (hd : ∀ q ∈ D, 5 < q.val)
    (hm : ∀ q ∈ D, ρ.Multiplicative q) :
    X.Short ρ D := by
  obtain ⟨S,hu,A,f,v,s,o,d⟩ := h
  obtain ⟨C,t⟩ := A.restore v.1 v.2 s ρ hr hu.2 o
  have ne (q) (hq : q ∈ D) : q ≠ p := by
    rintro rfl; specialize hd _ hq; have := X.small; omega
  have ne3 (q) (hq : q ∈ D) : q ≠ prime3 := by
    rintro rfl; exact (by decide : ¬ 5 < prime3.val) (hd _ hq)
  choose! σ k hk using fun q hq => control hr (ne q hq) (ne3 q hq) (hm q hq)
  let m := D.sup k
  let K : Level := ⟨fun q => if q ∈ S then f.b.K q else ⊤, by
    filter_upwards [show ∀ᶠ q in cofinite, q ∉ S from by simp] with q hq
    exact _root_.ite_eq_right hq⟩
  refine ⟨K,C*(1+m),fun q => if q ∈ D then σ q else 1,fun q => ?_,fun n nh => ?_⟩
  · dsimp only
    split
    next h => exact (hk q h).1
    next => exact .inl rfl
  obtain ⟨x,b,ord,he,out,sh⟩ := t (n+m) (by omega)
  refine ⟨_,adjust_order x n m ord,?_,(sh.nsmul _).mono ?_,?_,?_⟩
  · intro q hq
    change FixedAt q (if q ∈ S then _ else _) _
    split
    next a => exact (b.fixed q a hq).smul _
    next a => exact (out q a).smul _
  · rw [mul_assoc,add_mul,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ nh) _)
  · intro g
    rw [map_nsmul,he,smul_comm]
  · intro q hq
    have i : FixedAt q (iw q) x := (d q hq).2 ▸ b.fixed q (d q hq).1 (ne q hq)
    refine ⟨i.smul _,?_⟩
    simpa only [_root_.ite_eq_left hq] using (hk q hq).2 m (Finset.le_sup hq) x he i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
