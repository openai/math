module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Scenes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Pick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.API

/-!
# Selection for countably many observables
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

variable {p : Place} {ι : Type*} {H : TF Base (AlgebraicClosure ℚ)}

namespace Frame

variable {F : Frame ι} {i : ι}

theorem Reads.add {f g : Draw p → ℝ} {L L'}
    (h : F.Reads f L) (k : F.Reads g L') :
    F.Reads (fun a => f a + g a) (L+L') := by
  obtain ⟨X,r,val⟩ := h
  obtain ⟨Y,s,wel⟩ := k
  refine ⟨fun n => (X n).ten (Y n),(r.and s).mono (fun _ t => t.1.ten t.2),?_⟩
  intro a i ha
  obtain ⟨full,v⟩ := val a i ha
  obtain ⟨full',w⟩ := wel a i ha
  exact ⟨(full.and full').mono fun _ h => h.1.ten h.2,
    (v.add w).congr' ((full.and full').mono fun n h =>
      (h.1.vol_ten h.2 (a.fits n).sharp).symm)⟩

/-- Restricted class of draws for comparison. -/
structure Match (F : Frame ι) (H : TF Base (AlgebraicClosure ℚ)) (i : ι) (a : Draw p) : Prop where
  on : F.On a i
  above : ∀ n, Above H F.K a.g (a.P n)

theorem run (good : ArchGood H) {g} (hg : g ∈ F.S i)
    {z} (hz : ∀ n, ‖z n‖ = F.ρ)
    {P : ∀ n, Price Base (p.lam n)} (hp : ∀ n, Above H F.K g (P n)) :
    ∃ a : Draw p, F.Match H i a ∧ a.g = g ∧ a.z = z ∧ a.P = P := by
  choose σ _ fits using fun n => hp n
  exact ⟨⟨g,z,H,good.triv,good.realizes,σ,P,fits⟩,⟨⟨hg,hz⟩,hp⟩,rfl,rfl,rfl⟩

theorem seed (good : ArchGood H) (p) {g} (hg : g ∈ F.S i) {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ = F.ρ) :
    ∃ a : Draw p, F.Match H i a ∧ a.g = g ∧ a.z = z := by
  choose P hp using fun n => good.exists_over_alg (p.pos n) F.K.val.toRingHom (res F.K g)
  obtain ⟨a,h,e,v,-⟩ := run good hg hz hp
  exact ⟨a,h,e,v⟩

theorem exists_match (F : Frame ι) (good : ArchGood H) (p) (i) :
    ∃ a : Draw p, F.Match H i a := by
  obtain ⟨_,h⟩ := F.nonempty i
  obtain ⟨a,v,-⟩ := seed good p h (z:=fun _ => F.ρ) (by simp [F.radius.le])
  exact ⟨a,v⟩

theorem Valid.sub (v : F.Valid) (i) :
    ∃ T ⊆ F.S i, T.Finite ∧ Thick F.K T F.δ := by
  have := v.finite
  let : NumberField F.K := ⟨⟩
  let s := res F.K '' F.S i
  choose g hg eq using fun t : s => t.prop
  have sub : Set.range g ⊆ F.S i := by rintro _ ⟨t,rfl⟩; exact hg _
  have e : res F.K '' Set.range g = s :=
    Set.Subset.antisymm (Set.image_mono sub) (fun y hy => ⟨_,⟨_,rfl⟩,eq ⟨y,hy⟩⟩)
  refine ⟨_,sub, Set.finite_range _, ?_⟩
  rw [Thick, e]
  exact v.thick i

private theorem uniform (good : ArchGood H)
    {X : ℕ → Probe}
    (full : ∀ a : Draw p, F.Match H i a → ∀ᶠ n in p.u, (X n).Full a.g (a.z n))
    {g} (hg : g ∈ F.S i) :
    ∀ᶠ n in p.u, ∀ y, ‖y‖ = F.ρ → (X n).Full g y := by
  have this (n) : ∃ z, ‖z‖ = F.ρ ∧ ((X n).Full g z → ∀ y, ‖y‖ = F.ρ → (X n).Full g y) := by
    by_cases h : ∀ y, ‖y‖ = F.ρ → (X n).Full g y
    · exact ⟨F.ρ,by simp [F.radius.le],fun _ => h⟩
    push Not at h
    obtain ⟨z,hz,e⟩ := h
    exact ⟨z,hz,fun o => (e o).elim⟩
  choose z hz h using this
  obtain ⟨a,ma,rfl,rfl⟩ := seed good p hg hz
  exact (full a ma).mono h

private theorem patch (good : ArchGood H) {g} (hg : g ∈ F.S i)
    (W : ∀ n, ℂ → Price Base (p.lam n) → Prop)
    (ev : ∀ᶠ n in p.u, ∃ y, ‖y‖ = F.ρ ∧ ∃ Q, Above H F.K g Q ∧ W n y Q) :
    ∃ a : Draw p, F.Match H i a ∧ a.g = g ∧ ∀ᶠ n in p.u, W n (a.z n) (a.P n) := by
  have this (n) : ∃ y Q, ‖y‖ = F.ρ ∧ Above H F.K g Q ∧
      ((∃ y, ‖y‖ = F.ρ ∧ ∃ Q, Above H F.K g Q ∧ W n y Q) → W n y Q) := by
    by_cases h : ∃ y, ‖y‖ = F.ρ ∧ ∃ Q, Above H F.K g Q ∧ W n y Q
    · obtain ⟨y,hy,Q,hq,w⟩ := h
      exact ⟨y,Q,hy,hq,fun _ => w⟩
    obtain ⟨Q,hq⟩ := good.exists_over_alg (p.pos n) F.K.val.toRingHom (res F.K g)
    exact ⟨F.ρ,Q,by simp [F.radius.le],hq,fun o => (h o).elim⟩
  choose z Q hz hq h using this
  obtain ⟨a,ma,rfl,rfl,rfl⟩ := run good hg hz hq
  exact ⟨a,ma,rfl,ev.mono h⟩

theorem Reads.compare (good : ArchGood H) (v : F.Valid)
    {f : Draw p → ℝ} {L} (reads : F.Reads f L)
    {a} (ma : F.Match H i a) (j) {ε} (he : 0 < ε) :
    ∃ b, F.Match H j b ∧ f a ≤ f b + F.δ*L + ε := by
  have := v.finite
  let : NumberField F.K := ⟨⟩
  obtain ⟨X,ready,val⟩ := reads
  obtain ⟨T,sub,fin,th⟩ := v.sub j
  have full : ∀ᶠ n in p.u, ∀ g ∈ T, ∀ y, ‖y‖ = F.ρ → (X n).Full g y :=
    (eventually_all_finite fin).mpr fun _ hg =>
      uniform good (fun b mb => (val b j mb.on).1) (sub hg)
  let W g n y (Q : Price Base (p.lam n)) :=
    (X n).vol (a.P n) a.g (a.z n) ≤ (X n).vol Q g y + F.δ * L + ε
  obtain ⟨fa,va⟩ := val a i ma.on
  have ev : ∀ᶠ n in p.u, ∃ g ∈ T, ∃ y, ‖y‖ = F.ρ ∧ ∃ Q, Above H F.K g Q ∧ W g n y Q := by
    filter_upwards [ready,fa,full] with n r h k
    exact r.compare good v.density th fin F.radius (ma.on.circle n) (ma.above n) h k he
  obtain ⟨g,hg,w⟩ := (Ultrafilter.eventually_exists_mem_iff fin).mp ev
  obtain ⟨b,mb,rfl,h⟩ := patch good (sub hg) (W g) w
  exact ⟨b,mb,le_of_tendsto_of_tendsto va
    (((val b j mb.on).2.add_const _).add_const _) h⟩

end Frame

namespace Scene

variable {S : Scene ι} {f g : ℕ → Draw p → ℝ}

theorem Good.add (h : S.Good f) (k : S.Good g) :
    S.Good (fun n a => f n a + g n a) where
  reads := by
    obtain ⟨C,c,r⟩ := h.reads
    obtain ⟨D,d,s⟩ := k.reads
    refine ⟨C+D,add_pos c d, ?_⟩
    filter_upwards [r,s] with n r s
    rw [add_mul]; exact r.add s
  converges a i on := by
    obtain ⟨x,hx⟩ := h.converges a i on
    obtain ⟨y,hy⟩ := k.converges a i on
    exact ⟨x+y,by simp only [Goes,add_div]; exact Tendsto.add hx hy⟩

abbrev Action (S : Scene ι) (p H i n) :=
  {a : Draw p // (S.frame n).Match H i a}

theorem Good.dominates (h : S.Good f)
    (good : ArchGood H)
    (i) (x : ∀ n, S.Action p H i n)
    (v) (hv : S.Goes (fun n => f n (x n).val) v) (j) :
    ∃ (y : ∀ n, S.Action p H j n) (w : ℝ),
      S.Goes (fun n => f n (y n).val) w ∧ v ≤ w := by
  obtain ⟨C,-,r⟩ := h.reads
  have ne (n) : Nonempty (S.Action p H j n) :=
    let ⟨a,ha⟩ := (S.frame n).exists_match good p j
    ⟨a,ha⟩
  let err (n) := (C+1)*((S.frame n).δ*(S.frame n).M / S.R n)
  have ev : ∀ᶠ n in S.U, ∃ b : S.Action p H j n,
      f n (x n).val / S.R n ≤ f n b.val / S.R n + err n := by
    filter_upwards [S.valid,r] with n vn rn
    obtain ⟨b,mb,le⟩ := rn.compare good vn (x n).prop j
      (mul_pos (lt_of_lt_of_le zero_lt_one vn.density) (lt_of_lt_of_le zero_lt_one vn.height))
    refine ⟨⟨b,mb⟩,(div_le_div_of_nonneg_right le (S.frame n).scale.le).trans_eq ?_⟩
    change (_ / S.R n) = f n b / S.R n + err n
    unfold err; ring
  choose! y hy using fun n (mem :
    ∃ b : S.Action p H j n, f n (x n).val / S.R n ≤ f n b.val / S.R n + err n) => mem
  obtain ⟨w,hw⟩ := h.converges _ j (fun n => (y n).prop.on)
  have ht : Tendsto err S.U (𝓝 0) := by simpa using S.small.const_mul (C+1)
  exact ⟨y,w,hw, (le_of_tendsto_of_tendsto hv (Tendsto.add hw ht) (ev.mono hy)).trans_eq (add_zero _)⟩

theorem select (S : Scene ι) {J : Type*} [Countable J]
    (test : J → ℕ → Draw p → ℝ) (ht : ∀ j, S.Good (test j)) :
    ∃ a : ι → ℕ → Draw p, (∀ i, S.On (a i) i) ∧
      ∀ j, ∃ v, ∀ i, S.Goes (fun n => test j n (a i n)) v := by
  obtain ⟨H,good⟩ := exists_archGood Base
  have ne (i n) : Nonempty (S.Action p H i n) :=
    let ⟨a,ha⟩ := (S.frame n).exists_match good p i
    ⟨a,ha⟩
  let eval (f : ℕ → Draw p → ℝ) (i n) (x : S.Action p H i n) := f n x.val / S.R n
  refine (pick (tendsto_id'.mpr S.top) (fun t => ∃ f, S.Good f ∧ t = eval f)
    (test:=fun j => eval (test j)) ?_ ?_ ?_ (fun j => ⟨_, ht j,rfl⟩)).elim (fun x hx =>
      ⟨fun i n => (x i n).val,fun i n => (x i n).prop.on,hx⟩)
  · rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨_,h.add k,by funext; exact (add_div ..).symm⟩
  · rintro _ ⟨f,h,rfl⟩ i x
    exact h.converges _ i (fun n => (x n).prop.on)
  · rintro _ ⟨f,h,rfl⟩
    exact h.dominates good

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
