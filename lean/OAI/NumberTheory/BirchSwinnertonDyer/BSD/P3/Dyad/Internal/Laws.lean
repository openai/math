module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Flip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Triangle

/-!
# Applying the standard test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open _root_.CategoryTheory CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

variable [P.Saturated]

open Paired

namespace Snap

section Det

variable {X Y : Ban ℝ P} {f g : X ⟶ X}

theorem L_log [IsIso f] (hf : Trim (f - 𝟙 _)) : L f = log f := by
  rw [L_eq,det,_root_.ite_eq_left ⟨hf,inferInstance⟩]

theorem L_std [IsIso f] (hf : Trim (f - 𝟙 _)) :
    std (L f) = rlog (read.map f) := by rw [L_log hf,log_eq hf]

theorem pane (hf : Trim (f - 𝟙 _)) :
    ∀ᶠ S : Foot (family X) in atTop, Pane (A := obj X) (shot.inc S.fence 0) (read.map f) := by
  filter_upwards [eventually_map.mp (eventually_catch (f := ar (f - 𝟙 _)) hf)] with S h
  have p : ∀ ξ, read.map (f - 𝟙 _) ξ ∈ Set.range (shot.inc S.fence 0) := h.hits shot 0
  rw [read.map_sub,read.map_id] at p
  exact ⟨shot.thin S.isometric 0,p⟩

theorem L_comp [IsIso f] [IsIso g] (hf : Trim (f - 𝟙 _)) (hg : Trim (g - 𝟙 _)) :
    L (f ≫ g) = L f + L g := by
  obtain ⟨_,p,q⟩ := ((pane hf).and (pane hg)).exists
  apply std_inj
  rw [map_add,L_std hf,L_std hg,L_std (hf.comp_sub_id hg),read.map_comp]
  exact rlog_comp p q

theorem L_conj (f : X ⟶ X) (u : X ⟶ Y) [IsIso u] :
    L (inv u ≫ f ≫ u) = L f := by
  by_cases h : Trim (f - 𝟙 _) ∧ IsIso f
  · obtain ⟨hf,m⟩ := h
    obtain ⟨_,p⟩ := (pane hf).exists
    apply std_inj
    rw [L_std hf,L_std (hf.conj_sub_id u)]
    symm
    exact rlog_iso p (read.map u) (iso_embeds u) (by rw [← read.map_comp,← read.map_comp,IsIso.hom_inv_id_assoc])
  · rw [L_eq,L_eq,det,det,_root_.ite_eq_right h,_root_.ite_eq_right]
    rintro ⟨hf,m⟩
    have : IsIso (u ≫ (inv u ≫ f ≫ u) ≫ inv u) := inferInstance
    exact h ⟨by simpa using hf.conj_sub_id (inv u),by simpa using this⟩

theorem L_map (s : BinSum X Y) {g : Y ⟶ Y} [IsIso f] [IsIso g]
    (hf : Trim (f - 𝟙 _)) (hg : Trim (g - 𝟙 _)) :
    L (s.map s f g) = L f + L g := by
  let t := Ban.bin X Y
  let u := s.map t (𝟙 _) (𝟙 _)
  rw [← L_conj _ u, show inv u ≫ s.map s f g ≫ u = t.map t f g by
    rw [IsIso.inv_comp_eq]
    simp [u,BinSum.map_map]]
  have h : Trim (t.map t f g - 𝟙 _) :=
    (trim_mat_sub_id_iff t).mpr ⟨hf,Trim.zero,Trim.zero,hg⟩
  apply std_inj
  rw [map_add,L_std hf,L_std hg,L_std h,Ban.bin_map,read_prodMap]
  obtain ⟨_,p⟩ := (pane hf).exists
  obtain ⟨_,q⟩ := (pane hg).exists
  exact rlog_prod p q

theorem nil_map {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {A : C} {a : A ⟶ A}
    (h : IsNilpotent (show End A from a - 𝟙 A)) :
    IsNilpotent (show End (F.obj A) from F.map a - 𝟙 _) := by
  obtain ⟨n,h⟩ := h
  erw [← F.map_id,← F.map_sub]
  refine ⟨n,?_⟩
  change (F.mapEnd A (a - 𝟙 A)) ^ n = _
  erw [← map_pow,h]
  exact F.map_zero A A

omit [P.Saturated] in
theorem iterate_pow {A : Space G P} (a : A ⟶ A) (n : ℕ) (ξ) :
    a^[n] ξ = (show A ⟶ A from (show End A from a) ^ n) ξ := by
  induction n generalizing ξ with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,ih,pow_succ]; rfl

theorem L_nilpotent (hf : Trim (f - 𝟙 _))
    (h : IsNilpotent (show End X from f - 𝟙 _)) : L f = 0 := by
  by_cases m : IsIso f
  · obtain ⟨_,p⟩ := (pane hf).exists
    obtain ⟨n,e⟩ := nil_map read h
    apply std_inj
    rw [map_zero,L_std hf]
    exact rlog_unipotent p n fun ξ => by erw [iterate_pow,e]; rfl
  · rw [L_eq,det,_root_.ite_eq_right (by simp [m])]

end Det

/-! ## Terms on the standard test -/

abbrev st (R : RR P) := Stage (lan R)
abbrev space (R : RR P) (k) := obj (st R k)
abbrev D (X : Duo P) : Odd (space X.R) := fun k => read.map (edge X k)
abbrev E (R : RR P) : Odd (space R) := fun k => read.map (baseD (lan R) k)
abbrev Ht (R : RR P) : Odd (space R) := fun k => read.map (baseH (lan R) k)

theorem E_eq (R : RR P) : E R = refD (lane (lan R)) := by
  funext k
  unfold E baseD
  rw [read.map_comp,read_snd,read_inl]; rfl

theorem Ht_eq (R : RR P) : Ht R = refH (lane (lan R)) := by
  funext k
  unfold Ht baseH
  rw [read.map_comp,read_fst,read_inr]; rfl

abbrev plans (R : RR P) := Plan.large (repeatLane (lan R))
abbrev inc {R : RR P} (A : Plan (repeatLane (lan R))) := Plan.map A shot 0

variable {R S : RR P} {X Y Z : Duo P}

theorem caught {k} {U : Ban ℝ P} {f : U ⟶ st R k} (hf : Trim f) :
    ∀ᶠ A in plans R, ∀ ξ, read.map f ξ ∈ Set.range (inc A k) :=
  (Plan.catches (X := family U) hf).mono fun _ h => Plan.range (Tight.const f) h shot 0

abbrev Live (X : Duo P) := TrimPair X ∧ Acyclic X

namespace Live

theorem run (p : Live X) : Running (repeatD (edge X)) :=
  running_one p.1 p.2

theorem good (p : Live X) : Good (D X) (E X.R) (Ht X.R) := by
  rw [E_eq,Ht_eq]
  exact (p.run.clean shot).good

theorem window (p : Live X) :
    ∀ᶠ A in plans X.R, Window (D X) (E X.R) (Ht X.R) (inc A) := by
  rw [E_eq,Ht_eq]
  exact (Plan.valid p.run).mono fun _ h => h.window p.run shot 0

theorem τ_torsion (p : Live X) : τ X = torsion (edge X) := by
  rw [τ_eq,tors,_root_.ite_eq_left p]

theorem score (p : Live X) : std (τ X) = relative (D X) (E X.R) (Ht X.R) := by
  rw [p.τ_torsion,E_eq,Ht_eq]
  exact rel_eq p.run

theorem τ_dead (p : ¬ Live X) : τ X = 0 := by rw [τ_eq,tors,_root_.ite_eq_right p]

theorem base (R : RR P) : Live (reference R) := ⟨trimPair_reference R, acyclic_reference R⟩

end Live

theorem D_base (R : RR P) : D (reference R) = E R :=
  funext fun k => congrArg read.map (basicD R k)

theorem τ_reference (R : RR P) : τ (reference R) = 0 := by
  have p := Live.base R
  obtain ⟨_,w⟩ := p.window.exists
  apply std_inj
  rw [map_zero,p.score]
  have g := p.good
  rw [D_base] at w g ⊢
  rw [relative_eq g w]
  exact sub_self _

/-! ## Parity reversal -/

theorem live_flip (X : Duo P) : Live X.flip ↔ Live X := by
  have a : Acyclic X.flip ↔ Acyclic X :=
    Pair.acyclic_flip_iff (X.map (Ban.forget ℝ P))
  refine and_congr ?_ a
  rw [trimPair_iff,trimPair_iff]
  constructor
  · intro h i
    rcases either2 i with rfl|rfl
    · exact h 1
    · exact h 0
  · exact fun h i => h (i+1)

omit [P.Saturated] in
private theorem rel_congr {U V : Idx → Obj G P} {d e h : Odd U} {d' e' h' : Odd V}
    (o : U = V) (pd : ∀ k, d k ≍ d' k) (pe : ∀ k, e k ≍ e' k)
    (ph : ∀ k, h k ≍ h' k) :
    relative d e h = relative d' e' h' := by
  subst V
  rw [show d = d' by funext k; exact eq_of_heq (pd k),
    show e = e' by funext k; exact eq_of_heq (pe k),
    show h = h' by funext k; exact eq_of_heq (ph k)]

theorem τ_flip (X : Duo P) : τ X.flip = -τ X := by
  by_cases p : Live X
  · obtain ⟨_,w⟩ := p.window.exists
    apply std_inj
    rw [map_neg,p.score,((live_flip _).mpr p).score,← relative_back p.good w]
    apply rel_congr
    · funext k; rcases k.cases with rfl|rfl <;> rfl
    all_goals intro k; rcases k.cases with rfl|rfl <;> exact HEq.rfl
  · rw [Live.τ_dead p,Live.τ_dead ((live_flip _).not.mpr p),neg_zero]

/-! ## Naturality -/

abbrev send (f : ∀ i, R i ⟶ S i) (k : Idx) : st R k ⟶ st S k :=
  (bin R k).map (bin S k) (f _) (f _)

abbrev dyn (f : ∀ i, R i ⟶ S i) : Even (space R) (space S) :=
  fun k => read.map (send f k)

theorem throughD {f : ∀ i, X.R i ⟶ Y.R i}
    (p : Paired.Inter X.blocks Y.blocks f) :
    Chain (D X) (D Y) (dyn f) := by
  intro k; unfold D dyn
  rw [← read.map_comp,← read.map_comp]
  exact congrArg read.map (p.block' ..)

theorem throughE (f : ∀ i, R i ⟶ S i) :
    Chain (E R) (E S) (dyn f) := by
  rw [← D_base,← D_base]
  exact throughD (Blocks.basic_inter f)

theorem throughHt (f : ∀ i, R i ⟶ S i) :
    Chain (Ht R) (Ht S) (dyn f) := by
  intro k; unfold Ht dyn
  rw [← read.map_comp,← read.map_comp]
  refine congrArg read.map ?_
  change _ ≫ (bin S k).fst ≫ (bin S k.bar).inr =
    ((bin R k).fst ≫ (bin R k.bar).inr) ≫ _
  simp [send]

theorem τ_iso (e : X ≅ Y) : τ X = τ Y := by
  have t : Live X ↔ Live Y := and_congr (trimPair_iso e) (acyclic_iso e)
  by_cases p : Live X
  · obtain ⟨_,w⟩ := p.window.exists
    apply std_inj
    rw [p.score,(t.mp p).score]
    have I (k) : IsIso (send e.hom.f k) := by unfold send; infer_instance
    have I (k) : IsIso (dyn e.hom.f k) := by unfold dyn; infer_instance
    exact relative_iso p.good (t.mp p).good w (fun k => iso_embeds _) (throughD e.hom.comm) (throughE _) (throughHt _)
  · rw [Live.τ_dead p,Live.τ_dead (t.not.mp p)]

theorem Live.catch_all (q : Live Y) (f : ∀ i, Y.R i ⟶ R i) :
    ∀ᶠ A in plans R, ∀ k ξ, dyn f k.bar (D Y k ξ - E Y.R k ξ) ∈ Set.range (inc A k.bar) := by
  apply eventually_all.mpr
  intro k
  have r : Trim (edge Y k - baseD (lan Y.R) k) := q.run.tamed k
  have w := caught (r.comp_right (send f k.bar))
  rw [read.map_comp,read.map_sub] at w
  exact w

theorem τ_triangular
    (s : ∀ i, SumFrame (X.R i) (Z.R i) (Y.R i))
    (hs : Paired.Inter X.blocks Y.blocks (fun i => (s i).inl))
    (ht : Paired.Inter Y.blocks Z.blocks (fun i => (s i).snd))
    (hf : TrimPair Y) (hx : Acyclic X) (hz : Acyclic Z) :
    τ Y = τ X + τ Z := by
  have p : Live X := ⟨hf.of_split_mono ⟨_,hs⟩ (fun i => (s i).fst) (fun i => (s i).inl_fst),hx⟩
  have q : Live Y := ⟨hf,acyclic_triangular s hs ht hx hz⟩
  have r : Live Z := ⟨hf.of_split_epi ⟨_,ht⟩ (fun i => (s i).inr) (fun i => (s i).inr_snd),hz⟩
  obtain ⟨_,a,u⟩ := (p.window.and (q.catch_all (fun i => (s i).fst))).exists
  obtain ⟨_,b,v⟩ := (r.window.and (q.catch_all (fun i => (s i).snd))).exists
  let t (k : Idx) :=
    ((bin Y.R k).fixed.interchange (s k.j) (s k.i) (bin X.R k).fixed (bin Z.R k).fixed).image read
  apply std_inj
  rw [map_add,p.score,q.score,r.score]
  exact relative_triangle t (fun _ => frame_embeds _) p.good q.good r.good (throughD (f := fun i => (s i).inl) hs) (throughD (f := fun i => (s i).snd) ht)
    (throughE (fun i => (s i).inl)) (throughE (fun i => (s i).snd)) (throughE (fun i => (s i).fst))
    (throughHt (fun i => (s i).fst)) (throughHt (fun i => (s i).snd)) a b u v

/-! ## Change of coordinates -/

variable {x y : Blocks R} {hx : IsDiff x} {hy : IsDiff y}

private theorem alter
    (p : Live (Pair.mk R x hx)) (q : Live (Pair.mk R y hy))
    (u : ∀ k, st R k ⟶ st R k)
    (hu : ∀ k, IsIso (u k))
    (hf : ∀ k, Trim (u k - 𝟙 _))
    (e : ∀ k, u k ≫ blockD y k = blockD x k ≫ u k.bar) :
    τ (Pair.mk R y hy) - τ (Pair.mk R x hx) = L (u 0) - L (u 1) := by
  obtain ⟨_,a,b,c⟩ := (p.window.and (q.window.and
    (eventually_all.mpr fun k => caught (hf k)))).exists
  simp only [read.map_sub, read.map_id] at c
  have t : Chain (D (Pair.mk R x hx)) (D (Pair.mk R y hy)) (fun k => read.map (u k)) := by
    intro k; unfold D
    rw [← read.map_comp, ← read.map_comp]
    exact congrArg read.map (e k)
  apply std_inj
  rw [map_sub,map_sub,p.score,q.score,L_std (hf 0),L_std (hf 1)]
  have r := relative_change (X := space R) p.good q.good t a b c
  exact r

private def reindex (u : ∀ i, (Ban.sums R i).pt ⟶ (Ban.sums R i).pt) (k : Idx) :
    st R k ⟶ st R k :=
  have h : (Ban.sums R k.i).pt = st R k := by rcases k.cases with rfl|rfl <;> rfl
  cast (congrArg (fun A => A ⟶ A) h) (u k.i)

theorem τ_change
    (s : Sums R)
    (u : ∀ i, (s i).pt ⟶ (s i).pt)
    (hu : ∀ i, IsIso (u i))
    (hu' : ∀ i, Trim (u i - 𝟙 _))
    (e : ∀ i, u i ≫ y.d s i = x.d s i ≫ u (i+1))
    (hf : TrimPair (Pair.mk R x hx))
    (h : Acyclic (Pair.mk R x hx)) :
    τ (Pair.mk R y hy) - τ (Pair.mk R x hx) = L (u 0) - L (u 1) := by
  have q : Live (Pair.mk R y hy) :=
    ⟨(trimPair_coord s u hu' e).mp hf, (acyclic_coord (X := Pair.mk R x hx) (Y := Pair.mk R y hy)
      (s := s) (t := s) u hu e).mp h⟩
  let t := Ban.sums R
  let n i := (s i).map (t i) (𝟙 _) (𝟙 _)
  let v i := inv (n i) ≫ u i ≫ n i
  have m (z : Blocks R) (i) : n i ≫ z.d t i = z.d s i ≫ n (i+1) :=
    (Paired.Inter.id _).d s t i
  have vf (i) : Trim (v i - 𝟙 _) := (hu' i).conj_sub_id (n i)
  have vi (i) : IsIso (v i) := by unfold v; infer_instance
  have w (i) : v i ≫ y.d t i = x.d t i ≫ v (i+1) := by
    unfold v
    rw [Category.assoc,Category.assoc,IsIso.inv_comp_eq,m,
      ← Category.assoc,e,Category.assoc,
      ← Category.assoc (n i),m,Category.assoc,IsIso.hom_inv_id_assoc]
  rw [← L_conj _ (n 0),← L_conj _ (n 1)]
  refine alter ⟨hf,h⟩ q (reindex v) (fun k => ?_) (fun k => ?_) (fun k => ?_)
  all_goals rcases k.cases with rfl|rfl
  · exact vi 0
  · exact vi 1
  · exact vf 0
  · exact vf 1
  · exact w 0
  · exact w 1

end Snap

/-! ## Restrict scalars -/

section
variable {𝕜 : Type} [RCLike 𝕜]

section Determinant

variable {X Y Z : Ban 𝕜 P}

theorem L_comp {f g : X ⟶ X} [IsIso f] [IsIso g]
    (hf : Trim (f - 𝟙 _)) (hg : Trim (g - 𝟙 _)) :
    L (f ≫ g) = L f + L g := by
  exact Snap.L_comp (f := f.real) (g := g.real) hf.real hg.real

theorem L_conj (f : X ⟶ X)
    (u : X ⟶ Y) [IsIso u] :
    L (inv u ≫ f ≫ u) = L f := by
  rw [← L_real,Ban.comp_real,Ban.inv_real,Ban.comp_real]
  exact Snap.L_conj f.real u.real

theorem L_nilpotent {f : X ⟶ X} (hf : Trim (f - 𝟙 _))
    (h : IsNilpotent (show End X from f - 𝟙 _)) : L f = 0 := by
  exact Snap.L_nilpotent (f := f.real) hf.real (Snap.nil_map (Ban.forgetReal 𝕜 P) h)

theorem L_map (s : BinSum X Y)
    {f : X ⟶ X} {g : Y ⟶ Y} [IsIso f] [IsIso g]
    (hf : Trim (f - 𝟙 _)) (hg : Trim (g - 𝟙 _)) :
    L (s.map s f g) = L f + L g := by
  exact Snap.L_map (s.image (Ban.forgetReal 𝕜 P)) (f := f.real) (g := g.real) hf.real hg.real

end Determinant

variable {X Y Z : Pair (Ban 𝕜 P) (ZMod 2)} {R : ZMod 2 → Ban 𝕜 P}

theorem τ_reference (R : ZMod 2 → Ban 𝕜 P) : τ (reference R) = 0 := by
  exact Snap.τ_reference (fun i => (R i).real)

theorem τ_iso (e : X ≅ Y) : τ X = τ Y := by
  exact Snap.τ_iso ((Pair.mapFunctor _ (Ban.forgetReal 𝕜 P)).mapIso e)

theorem τ_flip (X : Pair (Ban 𝕜 P) (ZMod 2)) : τ X.flip = -τ X := by
  exact Snap.τ_flip (X.map (Ban.forgetReal 𝕜 P))

theorem τ_triangular
    (s : ∀ i, SumFrame (X.R i) (Z.R i) (Y.R i))
    (hs : Paired.Inter X.blocks Y.blocks (fun i => (s i).inl))
    (ht : Paired.Inter Y.blocks Z.blocks (fun i => (s i).snd))
    (hf : TrimPair Y) (hx : Acyclic X) (hz : Acyclic Z) :
    τ Y = τ X + τ Z := by
  let F := Ban.forgetReal 𝕜 P
  exact Snap.τ_triangular (X := X.map F) (Y := Y.map F) (Z := Z.map F)
    (fun i => (s i).image F) (hs.map F) (ht.map F) hf.real hx hz

theorem τ_change {x y : Blocks R} {hx : IsDiff x} {hy : IsDiff y}
    (s : Sums R)
    (u : ∀ i, (s i).pt ⟶ (s i).pt)
    (hu : ∀ i, IsIso (u i))
    (hu' : ∀ i, Trim (u i - 𝟙 _))
    (e : ∀ i, u i ≫ y.d s i = x.d s i ≫ u (i+1))
    (hf : TrimPair (Pair.mk R x hx))
    (h : Acyclic (Pair.mk R x hx)) :
    τ (Pair.mk R y hy) - τ (Pair.mk R x hx) = L (u 0) - L (u 1) := by
  let F := Ban.forgetReal 𝕜 P
  refine Snap.τ_change (hx := hx.map F) (hy := hy.map F) (fun i => (s i).image F)
    (fun i => F.map (u i)) (fun _ => inferInstance) (fun i => (hu' i).real)
    ?_ hf.real h
  intro i
  rw [← Blocks.map_d,← Blocks.map_d,← F.map_comp,← F.map_comp,e]

end

/-! ## Sequential continuity

If the costs of a difference tend to zero at every fixed precision,
then on a sufficiently slow diagonal the germ maps coincide.
-/

theorem diag_τ (G : Grid) [G.Sparse] {X : ℕ → Duo P}
    (r : TamedPair X) (f : TightFill X) :
    G.seq (fun n => τ (X n)) = rT ((diag G).diff (stream X)) := by
  have a (n) : Snap.Live (X n) := ⟨r.trimPair _, f.acyclic _⟩
  rw [funext (fun n => (a n).τ_torsion)]
  exact ((running r f).sparse (diag G)).symm

theorem diag_L (G : Grid) [G.Sparse] {X : Fam ℕ P} {f : Ar X X} [∀ n, IsIso (f n)]
    (r : Tamed (fun n => f n - 𝟙 _))
    (t : Tight (fun n => inv (f n))) :
    G.seq (fun n => L (f n)) = rlog ((diag G).germ f) := by
  rw [funext (fun n => Snap.L_log (r.trim n))]
  exact (diag G).log_sparse r t

theorem τ_sub_tendsto_real
    {R : ℕ → ZMod 2 → Ban ℝ P}
    (x y : ∀ n, Blocks (R n))
    (hx : ∀ n, IsDiff (x n)) (hy : ∀ n, IsDiff (y n))
    (rx : TamedPair (fun n => Pair.mk _ _ (hx n)))
    (ry : TamedPair (fun n => Pair.mk _ _ (hy n)))
    (fx : TightFill (fun n => Pair.mk _ _ (hx n)))
    (fy : TightFill (fun n => Pair.mk _ _ (hy n)))
    (h : ∀ t i a, Tendsto (fun n => ocost ((x n).get t i - (y n).get t i) a) atTop (𝓝 0)) :
    Tendsto (fun n => τ (Pair.mk _ _ (hx n)) - τ (Pair.mk _ _ (hy n))) atTop (𝓝 0) := by
  obtain ⟨G,m,w⟩ := diag_germ (running rx fx).tight (running ry fy).tight
    ((vanishIdeal P).diff (x := x) (y := y) (fun t i => by
      simp only [Blocks.sub_get]
      exact h t i))
  apply (seq_eq (G := G)).mp
  rw [diag_τ G rx fx,diag_τ G ry fy]
  exact congrArg rT (funext w)

theorem L_sub_tendsto_real
    {X : ℕ → Ban ℝ P}
    (f g : ∀ n, X n ⟶ X n) [∀ n, IsIso (f n)] [∀ n, IsIso (g n)]
    (rf : Tamed (fun n => f n - 𝟙 _)) (rg : Tamed (fun n => g n - 𝟙 _))
    (tf : Tight (fun n => inv (f n))) (tg : Tight (fun n => inv (g n)))
    (h : ∀ a, Tendsto (fun n => ocost (f n - g n) a) atTop (𝓝 0)) :
    Tendsto (fun n => L (f n) - L (g n)) atTop (𝓝 0) := by
  obtain ⟨G,m,w⟩ := diag_germ (fun (_ : Unit) => tight_of_tamed rf)
    (fun _ => tight_of_tamed rg) (fun _ => h)
  apply (seq_eq (G := G)).mp
  rw [diag_L G rf tf,diag_L G rg tg,w ()]

variable {𝕜 : Type} [RCLike 𝕜]

theorem τ_sub_tendsto
    {R : ℕ → ZMod 2 → Ban 𝕜 P}
    (x y : ∀ n, Blocks (R n))
    (hx : ∀ n, IsDiff (x n)) (hy : ∀ n, IsDiff (y n))
    (rx : TamedPair (fun n => Pair.mk _ _ (hx n)))
    (ry : TamedPair (fun n => Pair.mk _ _ (hy n)))
    (fx : TightFill (fun n => Pair.mk _ _ (hx n)))
    (fy : TightFill (fun n => Pair.mk _ _ (hy n)))
    (h : ∀ t i a, Tendsto (fun n => ocost ((x n).get t i - (y n).get t i) a) atTop (𝓝 0)) :
    Tendsto (fun n => τ (Pair.mk _ _ (hx n)) - τ (Pair.mk _ _ (hy n))) atTop (𝓝 0) := by
  let F := Ban.forgetReal 𝕜 P
  refine τ_sub_tendsto_real _ _ (fun i => (hx i).map F) (fun i => (hy i).map F)
    rx.real ry.real fx.real fy.real (fun t i a => ?_)
  have w : Tendsto (fun n => ocost ((x n).get t i - (y n).get t i).real a) atTop (𝓝 0) := by
    simpa only [Ban.ocost_real] using h t i a
  cases t <;> exact w

theorem L_sub_tendsto
    {X : ℕ → Ban 𝕜 P}
    (f g : ∀ n, X n ⟶ X n) [∀ n, IsIso (f n)] [∀ n, IsIso (g n)]
    (rf : Tamed (fun n => f n - 𝟙 _)) (rg : Tamed (fun n => g n - 𝟙 _))
    (tf : Tight (fun n => inv (f n))) (tg : Tight (fun n => inv (g n)))
    (h : ∀ a, Tendsto (fun n => ocost (f n - g n) a) atTop (𝓝 0)) :
    Tendsto (fun n => L (f n) - L (g n)) atTop (𝓝 0) := by
  exact L_sub_tendsto_real (fun i => (f i).real) (fun i => (g i).real)
    rf.real rg.real (by simpa only [Ban.inv_real] using tf.real)
    (by simpa only [Ban.inv_real] using tg.real)
    (by simpa only [← Ban.sub_real,Ban.ocost_real] using h)

/-! ## Observable convergence and boundedness -/

variable {J : Type*} {X : J → Pair (Ban 𝕜 P) (ZMod 2)}

theorem family_result (r : TamedPair X) (f : TightFill X) :
    (∃ C : ℝ, ∀ j, |τ (X j)| ≤ C) ∧
    ∀ A : Net X, Net.Good A →
      TendstoUniformly A.proxy (fun j => τ (X j)) atTop := by
  let Y := fun j => (X j).map (Ban.forgetReal 𝕜 P)
  have m : Running (stream Y) := running r.real f.real
  have e (j) : τ (X j) = torsion (stream Y j) :=
    (show Snap.Live (Y j) from ⟨r.real.trimPair _,f.real.acyclic _⟩).τ_torsion
  simp only [e]
  refine ⟨m.bounded, fun A h => ?_⟩
  have w := (m.reads (valid_plan h.real r.real)).uniformly
  rw [← Net.proxy_real]
  simp only [read_plan] at w
  exact w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
