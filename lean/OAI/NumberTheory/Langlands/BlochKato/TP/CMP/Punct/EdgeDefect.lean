module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Tail
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Width
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Rigidity
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Cap.Cross
import Mathlib.Basic.ENNReal.Operations

/-!
# Two-endpoint defect formula

For one edge with specified gates at both endpoints, the defect
is the space of slot classes modulo those represented on
either gate. Inside a suitable support region (including one
unbounded in total in both directions), if the gate overlap
is bounded in total, then the defect is Stone of weight the
weight of the overlap.

This gives both pair-high reduction for clique quotients and the
critical-pair cohomology length calculation. No volume or exact
grading is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

section

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]

theorem sup_iInf_solid {ι : Type} [Nonempty ι]
    {p : Submodule E.R X} (hp : Solid p) (u : ι → Submodule E.R X)
    (hu : ∀ i, Shut (u i)) (hd : Directed (· ≥ ·) u) :
    p ⊔ (⨅ i, u i) = ⨅ i, p ⊔ u i := by
  refine le_antisymm (le_iInf fun i => sup_le_sup_left (iInf_le u i) p) ?_
  intro x hx
  obtain ⟨q,hq,hx',_⟩ := Loc.cover (E := E) x x
  let v (i : ι) := (p ⊔ q) ⊓ u i
  have hv (i) : Solid (v i) := (hp.sup hq).inf (hu i)
  have hd' : Directed (· ≥ ·) v := fun i j =>
    (hd i j).imp fun _ h => ⟨inf_le_inf_left _ h.1, inf_le_inf_left _ h.2⟩
  apply (sup_le_sup_left (show (⨅ i, v i) ≤ (⨅ i, u i) from iInf_mono (fun _ => inf_le_right)) p)
  rw [sup_iInf_of_solid hp.shut v (fun i => (hv i).shut)
    ⟨Classical.arbitrary ι, hv _⟩ hd', Submodule.mem_iInf]
  rw [Submodule.mem_iInf] at hx
  intro i
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hx i)
  have hb' : b ∈ p ⊔ q := by
    rw [← add_sub_cancel_left a b]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hx') (Submodule.mem_sup_left ha)
  exact Submodule.add_mem_sup ha ⟨hb',hb⟩

end

section

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {p q k l : Submodule E.R X}

theorem mass_eq_left (hle : q ≤ p) (h : p ≤ k ⊔ q) : mass p k = mass q k := by
  have m := Submodule.map_mono (f := k.mkQ) h
  exact congrArg wt (le_antisymm (by simpa using m) (Submodule.map_mono hle))

theorem mass_mod_add (h : q ≤ p) (k) :
    mass p (q ⊔ k) + mass q k = mass p k := by
  have e : mass (p ⊓ (q ⊔ k)) k = mass q k :=
    mass_eq_left (le_inf h le_sup_left) (inf_le_right.trans (sup_comm ..).le)
  rw [← e]
  exact mass_add p le_sup_right

theorem mass_h (p k : Submodule E.R X) :
    mass p k = E.h (Set.univ : Set p) (k.comap p.subtype : Set p) := by
  let f := k.mkQ.comp p.subtype
  have hk : f.ker = k.comap p.subtype := by
    rw [show f.ker = k.mkQ.ker.comap p.subtype from rfl, Submodule.ker_mkQ]
  have e : f.range = p.map k.mkQ := by simp [f, LinearMap.range_comp]
  rw [mass, ← e, ← hk]
  exact E.length_range f

theorem mass_eq_right (h : p ⊓ k = p ⊓ l) : mass p k = mass p l := by
  rw [mass_h,mass_h]
  have e := congrArg (Submodule.comap p.subtype) h
  simp at e
  rw [e]

theorem mass_iInf {ι : Type} (hp : Solid p) (u : ι → Submodule E.R X)
    (hu : ∀ i, Shut (u i)) (hd : Directed (· ≥ ·) u) :
    mass p (⨅ i, u i) = ⨆ i, mass p (u i) := by
  simp only [mass_h, Submodule.comap_iInf, Submodule.coe_iInf]
  apply hp.stone.h_iInter _ (fun i => hu i hp.stone _)
  exact fun i j => (hd i j).imp fun _ h =>
    ⟨Submodule.comap_mono h.1, Submodule.comap_mono h.2⟩

end

/-- An edge with two endpoint intervals. -/
structure Twin {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι) where
  i : ι
  j : ι
  ne : i ≠ j
  a : ℝ
  b : ℝ
  r : ℝ
  t : ℝ
  rpos : 0 < r
  tpos : 0 < t
  broad : D.Broad

namespace Twin

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} (T : Twin D)
  {s : Set (ι → ℝ)}

/-- Left and right gates. -/
abbrev left := gate T.i T.a T.r

abbrev right := gate T.j T.b T.t

abbrev tails := T.left ∪ T.right

abbrev overlap := T.left ∩ T.right

abbrev span := T.r + T.t

abbrev K := D.K T.i T.j T.span

/-- Classes with tails representatives in the region. -/
def kernel (s) := D.part (s ∩ T.tails) ⊔ T.K

/-- The defect as an actual module (submodule of a quotient). -/
def defect (s) := (D.part s).map (T.kernel s).mkQ

/-- Region invariance: both rewrites. -/
structure Region (s : Set (ι → ℝ)) : Prop where
  left (w a) : D.Keeps (D.R T.i T.j w a) s
  right (w a) : D.Keeps (D.R T.j T.i w a) s

/-- Both gates lie in quadrants. -/
structure Guard (s : Set (ι → ℝ)) : Prop where
  left (a w) : ∃ q, s ∩ gate T.i a w ⊆ quad q
  right (a w) : ∃ q, s ∩ gate T.j a w ⊆ quad q

theorem tail_high (C : Cap D) {x}
    (hx : D.On x T.tails) (hk : x ∈ C.K T.i T.j T.span) :
    x ∈ C.highPart := by
  classical
  obtain ⟨_,_,step⟩ := T.broad 1
  obtain ⟨z,_,_,⟨zi,zj⟩,_⟩ := fresh_two step.many T.i T.j T.i T.j
  let S : Finset ι := {T.i,T.j}
  let a (k) := if k = T.i then T.a else T.b
  let w (k) := if k = T.i then T.r else T.t
  refine C.tail_high (S := S) (a := a) (w := w) (z := z) T.broad
    (fun _ _ => by dsimp [w]; split; exact T.rpos; exact T.tpos) (by simp [S,zi,zj]) (hx.mono ?_) ?_
  · intro p hp i hi j hj ne
    simp [S] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (ne rfl).elim
    · simpa [a,w,T.ne.symm] using hp
    · rw [or_comm]; simpa [a,w,T.ne.symm] using hp
    · exact (ne rfl).elim
  · have h : T.K ≤ D.clique S w := by
      simpa [w,K,span,T.ne.symm] using D.le_clique
        (show T.i ∈ S by simp [S]) (show T.j ∈ S by simp [S]) w
    exact (sup_le_sup h le_rfl) hk

theorem tails_part (s) :
    D.part (s ∩ T.tails) = D.part (s ∩ T.left) ⊔ D.part (s ∩ T.right) := by
  -- s need not mask; split by the left gate
  refine le_antisymm (fun x hx => ?_)
    (sup_le (D.part_mono (fun _ h => ⟨h.1,.inl h.2⟩))
      (D.part_mono (fun _ h => ⟨h.1,.inr h.2⟩)))
  have mask : D.Mask T.left := D.mask_gate ..
  have h := D.mem_part.mp hx
  rw [← mask.split x]
  exact Submodule.add_mem_sup
    (((h.left.cut _).inter (D.on_cut ..)).mem)
    ((((h.cut T.leftᶜ).inter (D.on_cut ..)).mono (t := s ∩ T.right) (fun _ hx =>
      ⟨hx.1.1, hx.1.2.resolve_left hx.2⟩)).mem)

private theorem clip (C : Cap D) (s) :
    mass (D.part s) (C.K T.i T.j T.span) =
      mass (D.part (C.below ∩ s)) (C.K T.i T.j T.span) := by
  refine mass_eq_left (D.part_mono Set.inter_subset_right) (fun x hx => ?_)
  rw [← sub_add_cancel x (C.cut x)]
  exact Submodule.add_mem_sup (C.high_le (SModEq.sub_mem.mp (C.mod_cut _).symm))
    ((C.on_cut _).inter (C.keeps_cut _ (D.mem_part.mp hx))).mem

private theorem clip_tails (C : Cap D) (s) :
    mass (D.part (s ∩ T.tails)) (C.K T.i T.j T.span) =
      wt (D.part ((C.below ∩ s) ∩ T.tails)) := by
  rw [T.clip, ← Set.inter_assoc, mass]
  apply wt_map
  rw [Submodule.ker_mkQ, disjoint_iff]
  refine bot_unique (fun x hx => ?_)
  have h := D.mem_part.mp hx.1
  exact (C.cut_eq h.left.left).symm.trans (C.zero_cut.mpr (T.tail_high C h.right hx.2))

private theorem clip_chart (C : Cap D) {i j : ι} (hne : i ≠ j)
    (h : ∀ w a, D.Keeps (D.R i j w a) s) :
    C.Chart (D.part (C.below ∩ s)) i j where
  ne := hne
  below := D.part_mono Set.inter_subset_left
  rewrite w a := fun _ hx => ((C.below_R ..).inter
    (C.keeps_cut _ (h w a (D.mem_part.mp hx).right))).mem
  slice _ _ := fun _ hx => ((D.mem_part.mp hx).slice ..).mem

private theorem clip_formula (h : T.Region s) (g : T.Guard s) (C : Cap D) :
    mass (D.part s) (D.part (s ∩ T.tails) ⊔ C.K T.i T.j T.span) =
      wt (D.part ((C.below ∩ s) ∩ T.overlap)) := by
  let u := C.below ∩ s
  have ch := clip_chart C T.ne h.left
  have ch' := clip_chart C T.ne.symm h.right
  have he :
      mass (D.part s) (C.K T.i T.j T.span) =
        wt (D.part (u ∩ T.overlap)) + wt (D.part (u ∩ T.tails)) := by
    rw [T.clip]
    change C.width (D.part u) T.i T.j (T.r + T.t) = _
    have flip : C.width (D.part u) T.i T.j T.t = C.width (D.part u) T.j T.i T.t := by
      rw [Cap.width,C.sym]; rfl
    rw [← ch.add T.rpos.le T.tpos.le, flip, ← ch.gate_wt T.a, ← ch'.gate_wt T.b]
    have meet : D.part (u ∩ T.overlap) = D.part (u ∩ T.left) ⊓ D.part (u ∩ T.right) := by
      rw [← D.part_inter]; congr 1; ext; simp [overlap]; tauto
    rw [add_comm (wt (D.part (u ∩ T.overlap))), meet, T.tails_part, wt_sup_add,
      D.part_inter u T.left, D.part_inter u T.right]
  have fin : mass (D.part s) (C.K T.i T.j T.span) < ⊤ := by
    obtain ⟨q,hq⟩ := g.left T.a T.span
    rw [T.clip]
    change C.width (D.part u) T.i T.j T.span < ⊤
    rw [← ch.gate_wt T.a, ← D.part_inter]
    apply D.wt_finite (s := q) (b := C.b)
    exact D.part_mono (fun _ hp => ⟨hq ⟨hp.1.2,hp.2⟩, hp.1.1⟩)
  have ft : wt (D.part (u ∩ T.tails)) < ⊤ :=
    LE.le.trans_lt (by rw [he]; exact le_add_self) fin
  have eq := mass_mod_add (D.part_mono (show s ∩ T.tails ⊆ s from Set.inter_subset_left))
    (C.K T.i T.j T.span)
  rw [T.clip_tails, he] at eq
  exact (ENNReal.add_left_inj ft.ne).mp eq

private theorem tails_solid (g : T.Guard s) : Solid (D.part (s ∩ T.tails)) := by
  obtain ⟨_,hi⟩ := g.left T.a T.r
  obtain ⟨_,hj⟩ := g.right T.b T.t
  rw [T.tails_part]
  exact (D.solid_part hi).sup (D.solid_part hj)

private theorem ker_shut (g : T.Guard s) : Shut (T.kernel s) := by
  rw [kernel, sup_comm]
  exact (D.shut_K ..).sup (T.tails_solid g)

private theorem reps (h : T.Region s) (g : T.Guard s) :
    ∃ p : Submodule E.R X, Solid p ∧ p ≤ D.part s ∧ D.part s ≤ T.K ⊔ p := by
  obtain ⟨_,hi⟩ := g.left T.a T.span
  refine ⟨_, D.solid_part hi, D.part_mono Set.inter_subset_left, fun x hx => ?_⟩
  rw [← sub_add_cancel x (D.R T.i T.j T.span T.a x)]
  exact Submodule.add_mem_sup (SModEq.sub_mem.mp (D.mod_R ..).symm)
    ((h.left _ _ (D.mem_part.mp hx)).inter (D.gate_R T.ne ..)).mem

private theorem guarded_formula (h : T.Region s) (g : T.Guard s)
    (b : ℝ) (hb : s ∩ T.overlap ⊆ low total b) :
    mass (D.part s) (T.kernel s) = wt (D.part (s ∩ T.overlap)) := by
  let C (a : ℝ) : Cap D := ⟨a⟩
  let k (a : ℝ) := (C a).K T.i T.j T.span
  have ks (a) : Shut (k a) := by
    dsimp [k]
    rw [← (C a).ker_R _ _ _ T.a]
    exact shut_ker _
  have km : Antitone k := fun a b h => (C b).K_le h
  have ke : (⨅ a, k a) = T.K := by
    refine le_antisymm (fun x hx => ?_) (le_iInf (fun a => (C a).base_le))
    rw [Submodule.mem_iInf] at hx
    apply (D.zero_R (a := T.a)).mp
    have ha : D.On (D.R T.i T.j T.span T.a x) (⋂ a, high total a) :=
      (D.on_iInter (fun _ => closed_high cont_total _)).mpr fun a =>
        D.mem_part.mp ((C a).zero_cut.mp ((C a).zero_R.mpr (hx a)))
    exact ha.zero (fun p hp =>
      (lt_add_one (total p)).not_ge (Set.mem_iInter.mp hp (total p + 1)))
  let u a := D.part (s ∩ T.tails) ⊔ k a
  have us (a) : Shut (u a) := by
    dsimp [u]
    rw [sup_comm]
    exact (ks a).sup (T.tails_solid g)
  have um : Antitone u := fun _ _ h => sup_le_sup le_rfl (km h)
  obtain ⟨p,ps,pl,pg⟩ := T.reps h g
  have mono : T.K ≤ T.kernel s := le_sup_right
  rw [mass_eq_left pl (pg.trans (sup_le_sup mono le_rfl)),
    kernel, ← ke, sup_iInf_solid (T.tails_solid g) k ks km.directed_ge,
    mass_iInf ps u us um.directed_ge]
  have cost (a) : mass p (u a) = wt (D.part (((C a).below ∩ s) ∩ T.overlap)) := by
    have ma : T.K ≤ u a := (C a).base_le.trans le_sup_right
    rw [← mass_eq_left pl (pg.trans (sup_le_sup ma le_rfl))]
    exact T.clip_formula h g _
  refine le_antisymm (iSup_le fun a => ?_) ?_
  · rw [cost]
    exact wt_mono (D.part_mono (fun _ hp => ⟨hp.1.2,hp.2⟩))
  · refine le_iSup_of_le b ?_
    rw [cost]
    exact wt_mono (D.part_mono (fun _ hp => ⟨⟨hb hp,hp.1⟩, hp.2⟩))

private theorem region_high (h : T.Region s) (a) : T.Region (s ∩ high total a) where
  left w u := fun _ hx => (h.left w u hx.left).inter (D.total_R.on hx.right)
  right w u := fun _ hx => (h.right w u hx.left).inter (D.total_R.on hx.right)

private theorem kernel_high (s a) {x} (hx : D.On x (high total a)) :
    x ∈ T.kernel s ↔ x ∈ T.kernel (s ∩ high total a) := by
  have mono : T.kernel (s ∩ high total a) ≤ T.kernel s :=
    sup_le_sup (D.part_mono (fun _ hp => ⟨hp.1.1,hp.2⟩)) le_rfl
  refine ⟨?_, fun h => mono h⟩
  intro h
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  let C : Cap D := ⟨a⟩
  have uk : u ∈ C.K T.i T.j T.span := by
    rw [← add_sub_cancel_right u v]
    exact Submodule.sub_mem _ (C.high_le hx.mem) (C.base_le hv)
  have hon := D.mem_part.mp hu
  have high := D.mem_part.mp (T.tail_high C hon.right uk)
  exact Submodule.add_mem_sup ((hon.left.inter high).inter hon.right).mem hv

theorem kernel_shut (guard : ∀ a, T.Guard (s ∩ high total a)) : Shut (T.kernel s) := by
  intro Y _ _ hy f
  obtain ⟨y,gen⟩ := hy.compact.resolve_left Set.univ_nonempty.ne_empty
  obtain ⟨r,hr⟩ := D.cover (f y)
  let a := total r
  have h (x : Y) : f x ∈ D.part (high total a) := by
    exact (E.stable_submodule ((D.part (high total a)).comap f)).orbit_subset
      (x := y) hr.total.mem (show x ∈ MulAction.orbit E.M y from gen ▸ trivial)
  have e : (T.kernel s).comap f = (T.kernel (s ∩ high total a)).comap f :=
    Submodule.ext (fun x => T.kernel_high _ a (D.mem_part.mp (h x)))
  rw [e]
  exact T.ker_shut (guard a) hy f

/-- Defect theorem. The guard may depend on the lower threshold imposing it. -/
theorem formula (h : T.Region s) (guard : ∀ a, T.Guard (s ∩ high total a))
    (l b : ℝ) (hb : s ∩ T.overlap ⊆ strip total l b) :
    Solid (T.defect s) ∧
      wt (T.defect s) = wt (D.part (s ∩ T.overlap)) := by
  have fin : wt (D.part (s ∩ T.overlap)) < ⊤ := by
    obtain ⟨q,hq⟩ := (guard l).left T.a T.r
    exact D.wt_finite (D.part_mono
      (fun _ hp => ⟨hq ⟨⟨hp.1,(hb hp).1⟩,hp.2.1⟩,(hb hp).2⟩))
  let f := (T.kernel s).mkQ
  let p a := (D.part (s ∩ high total a)).map f
  have := (T.kernel_shut guard).quotient
  have pl : Solid (p l) := by
    obtain ⟨r,hr,hl,hg⟩ := T.reps (T.region_high h l) (guard l)
    have e : p l = r.map f := by
      refine le_antisymm ?_ (Submodule.map_mono hl)
      have he := Submodule.map_mono (f := f) (hg.trans
        (sup_le_sup (show T.K ≤ T.kernel s from le_sup_right) le_rfl))
      simpa [f,p] using he
    rw [e]; exact hr.map _
  have cost (a) (ha : a ≤ l) : wt (p a) = wt (D.part (s ∩ T.overlap)) := by
    let u := s ∩ high total a
    have e : D.part u ⊓ T.kernel s = D.part u ⊓ T.kernel u :=
      Submodule.ext (fun _ => and_congr_right (fun hx => T.kernel_high _ _
        (D.mem_part.mp hx).right))
    have olap : u ∩ T.overlap = s ∩ T.overlap :=
      Set.ext fun _ => ⟨fun hp => ⟨hp.1.1,hp.2⟩,
        fun hp => ⟨⟨hp.1,ha.trans (hb hp).1⟩,hp.2⟩⟩
    rw [← olap]
    exact (mass_eq_right e).trans (T.guarded_formula (T.region_high h a) (guard a) b
      (fun _ hp => (hb ⟨hp.1.1,hp.2⟩).2))
  have stable (a) (ha : a ≤ l) : p l = p a :=
    pl.shut.eq_of_wt (by rwa [cost l le_rfl])
      (Submodule.map_mono (D.part_mono (fun _ hp => ⟨hp.1,ha.trans hp.2⟩)))
      (by rw [cost l le_rfl, cost a ha])
  have e : T.defect s = p l := by
    refine le_antisymm ?_ (Submodule.map_mono (D.part_mono Set.inter_subset_left))
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨q,hq⟩ := D.cover x
    rw [stable (min (total q) l) (min_le_right ..)]
    exact ⟨x, ((D.mem_part.mp hx).inter (hq.total.hi (min_le_left ..))).mem, rfl⟩
  rw [e]
  exact ⟨pl, cost l le_rfl⟩

end Twin
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
