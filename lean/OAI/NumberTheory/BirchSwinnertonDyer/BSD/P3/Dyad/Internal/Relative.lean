module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Window

/-!
# Pairings; relative determinant

The determinant is an instance of relative torsion. On any support
it is computed by the finite-growth log determinant.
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

variable {L K X : Idx → Obj G P}

variable {A B M N : Obj G P}

theorem seq_inl (M K : Obj G P) : SeqOK (inl : Elt M ⟶ Elt (M.prod K)) snd where
  zero := inl_snd
  fill _ _ l z := ⟨_,l.map fst,by rw [inl_app,← z,pair_eta]⟩
  left := reflects_inl
  right := covers_snd

theorem glog_prod [P.Saturated] (hA : SubexpRank A) (hB : SubexpRank B)
    (f : Elt A ⟶ Elt A) (g : Elt B ⟶ Elt B) [IsIso f] [IsIso g] :
    glog (mapProd f g) = glog f + glog g := by
  have e := defect_naturality (seq_inl A B) (seq_inl A B)
    hA.finiteSpace (hA.prod hB).finiteSpace hB.finiteSpace f (mapProd f g) g
    (by ext; simp) (by ext; simp)
  rw [add_comm,← sub_eq_zero,← e,sub_self]

/-! ## Log via a pairing -/

open Classical in
def pulse (f : Elt A ⟶ Elt A) (k : Idx) : Elt A ⟶ Elt A := if k = 0 then 𝟙 _ else f

@[simp] theorem pulse_zero (f : Elt A ⟶ Elt A) : pulse f 0 = 𝟙 (Elt A) := _root_.ite_eq_left rfl
@[simp] theorem pulse_one (f : Elt A ⟶ Elt A) : pulse f 1 = f :=
  _root_.ite_eq_right (by intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Idx.i h))

instance (f : Elt A ⟶ Elt A) [IsIso f] (k : Idx) : IsIso (pulse f k) := by
  unfold pulse; split <;> infer_instance

def tester (f : Elt A ⟶ Elt A) : Odd (Term (fun _ => A)) :=
  fun k => snd ≫ pulse f k ≫ inl

@[simp] theorem tester_app (f : Elt A ⟶ Elt A) (k x) :
    tester f k x = pair (pulse f k (snd x)) 0 := by simp [tester]

theorem tester_basis (f : Elt A ⟶ Elt A) :
    Chain (refD (fun _ => A)) (tester f)
      (fun k => mapProd (pulse f k.bar) (𝟙 (Elt A))) := by
  intro k; ext; simp

theorem tester_clean (f : Elt A ⟶ Elt A) [IsIso f] : Clean (tester f) :=
  (refSplit _).clean.iso (tester_basis f)

def rlog (f : Elt A ⟶ Elt A) := rT (tester f)

structure Pane (i : Elt M ⟶ Elt A) (f : Elt A ⟶ Elt A) : Prop extends Thin i where
  sub (ξ) : f ξ - ξ ∈ Set.range i

variable {i : Elt M ⟶ Elt A} {j : Elt N ⟶ Elt B} {f g : Elt A ⟶ Elt A} {r : Elt B ⟶ Elt B}

namespace Pane

theorem lift (w : Pane i f) : ∃ a, i ≫ f = a ≫ i := by
  obtain ⟨a,h⟩ := w.reflects.lift (f-𝟙 (Elt A)) w.sub
  exact ⟨i ≫ a + 𝟙 _,by simp [h]⟩

theorem iso (w : Pane i f) [IsIso f] {a : Elt M ⟶ Elt M}
    (h : i ≫ f = a ≫ i) : IsIso a := by
  have z (x) : f (i x) = i (a x) := app_congr h x
  have p : Reflects a := fun _ _ l => w.reflects (reflects_iso f (by rw [z]; exact l.map i))
  refine p.iso fun y => ?_
  obtain ⟨x,hx⟩ := w.sub (inv f (i y))
  exact ⟨y-x,w.reflects.inj (by rw [← z,map_sub,hx,inv_self_app,sub_sub_cancel,inv_self_app])⟩

theorem comp (w : Pane i f) (v : Pane i g) : Pane i (f ≫ g) := by
  refine ⟨w.toThin,fun ξ => ?_⟩
  obtain ⟨x,hx⟩ := w.sub ξ
  obtain ⟨y,hy⟩ := v.sub (f ξ)
  exact ⟨y+x,by rw [map_add,hx,hy,sub_add_sub_cancel,comp_app]⟩

theorem transport (w : Pane i f) {q : Elt A ⟶ Elt B} [IsIso q] (em : Embeds q)
    (h : f ≫ q = q ≫ r) : Pane (i ≫ q) r := by
  refine ⟨⟨w.subexp,w.embeds.comp em⟩,fun η => ?_⟩
  obtain ⟨ξ,rfl⟩ := (covers_iso q).surj η
  obtain ⟨x,hx⟩ := w.sub ξ
  exact ⟨x,by rw [comp_app,hx,map_sub,← comp_app,h,comp_app]⟩

theorem prod [P.Saturated] (w : Pane i f) (v : Pane j r) :
    Pane (mapProd i j) (mapProd f r) :=
  ⟨w.toThin.prod v.toThin, fun ξ => range_prod
    (by rw [map_sub,mapProd_app,fst_pair]; exact w.sub _) (by
      rw [map_sub,mapProd_app,snd_pair]; exact v.sub _)⟩

end Pane

variable [P.Saturated]

theorem rlog_eq (w : Pane i f) [IsIso f] {a : Elt M ⟶ Elt M}
    (h : i ≫ f = a ≫ i) : rlog f = glog a := by
  let L (_ : Idx) := A
  let K (_ : Idx) := M
  let m : Even K L := fun _ => i
  have v : Window (tester f) (refD L) (refH L) (termMap m) := by
    refine ref_window (fun _ => w.toThin) (fun k ξ => ?_)
    rw [tester_app,refD_app,sub_pair,sub_self]
    apply range_prod
    · rw [fst_pair]
      rcases k.cases with rfl|rfl
      · rw [pulse_zero,id_app,sub_self]; exact ⟨0,map_zero _⟩
      · rw [pulse_one]; exact w.sub _
    · rw [snd_pair]; exact ⟨0,map_zero _⟩
  have hp (k ξ) : pulse f k (i ξ) = i (pulse a k ξ) := by
    rcases k.cases with rfl|rfl
    · simp
    · simp only [pulse_one]; exact app_congr h ξ
  have c : Chain (tester a) (tester f) (termMap m) := by
    intro k; ext; simp [termMap,m,hp]
  have := w.iso h
  rw [rlog,rT,relative_eq (tester_clean f).good v,c.restriction v.reflects,
    (ref_chainD m).restriction v.reflects,trace_iso v.subexp (refSplit K).clean (tester_basis a)]
  simp [alt,glog_prod w.subexp w.subexp]

theorem rlog_full (hA : SubexpRank A) (f : Elt A ⟶ Elt A) [IsIso f] : rlog f = glog f :=
  rlog_eq (i := 𝟙 _) ⟨⟨hA,.id _⟩,fun _ => ⟨_,rfl⟩⟩ (by simp)

theorem rlog_comp (w : Pane i f) (v : Pane i g) [IsIso f] [IsIso g] :
    rlog (f ≫ g) = rlog f + rlog g := by
  obtain ⟨a,ha⟩ := w.lift
  obtain ⟨b,hb⟩ := v.lift
  have := w.iso ha
  have := v.iso hb
  rw [rlog_eq w ha,rlog_eq v hb,← glog_comp w.subexp.finiteSpace]
  exact rlog_eq (w.comp v) (by rw [← Category.assoc,ha,Category.assoc,hb,Category.assoc])

theorem rlog_iso (w : Pane i f) [IsIso f] [IsIso r]
    (q : Elt A ⟶ Elt B) [IsIso q] (em : Embeds q) (h : f ≫ q = q ≫ r) :
    rlog f = rlog r := by
  obtain ⟨a,ha⟩ := w.lift
  rw [rlog_eq w ha]
  exact (rlog_eq (w.transport em h) (by rw [Category.assoc,← h,← Category.assoc,ha,Category.assoc])).symm

theorem rlog_unipotent (w : Pane i f) [IsIso f]
    (k : ℕ) (hk : ∀ ξ, (f - 𝟙 (Elt A))^[k] ξ = 0) : rlog f = 0 := by
  obtain ⟨a,ha⟩ := w.lift
  have := w.iso ha
  have c : Function.Semiconj i ⇑(a - 𝟙 (Elt M)) ⇑(f - 𝟙 (Elt A)) := by
    intro ξ; rw [sub_app,sub_app,id_app,id_app,map_sub,← comp_app,← ha,comp_app]
  rw [rlog_eq w ha]
  exact glog_unipotent w.subexp.finiteSpace a k fun ξ =>
    w.reflects.inj (by rw [c.iterate_right k ξ,hk,map_zero])

theorem rlog_prod (w : Pane i f) (v : Pane j r) [IsIso f] [IsIso r] :
    rlog (mapProd f r) = rlog f + rlog r := by
  obtain ⟨a,ha⟩ := w.lift
  obtain ⟨b,hb⟩ := v.lift
  have := w.iso ha
  have := v.iso hb
  rw [rlog_eq w ha,rlog_eq v hb,← glog_prod w.subexp v.subexp]
  apply rlog_eq (w.prod v)
  ext; simp only [comp_app,mapProd_app,fst_pair,snd_pair]
  rw [← comp_app,ha,← comp_app j,hb]; rfl

/-! ## Change of coordinates -/

omit [P.Saturated] in
/-- Restriction intertwines. -/
theorem Chain.restrict {Y} {d : Odd X} {e : Odd Y}
    {r : Odd K} {s : Odd L} {i : Even K X} {j : Even L Y}
    {q : Even X Y} {u : Even K L} (h : Chain d e q) (hi : Chain r d i) (hj : Chain s e j)
    (m : ∀ k, Reflects (j k)) (sq : ∀ k, i k ≫ q k = u k ≫ j k) :
    Chain r s u := by
  intro k
  have := (m k.bar).mono
  rw [← cancel_mono (j k.bar),Category.assoc,← hj,← Category.assoc,
    ← sq,Category.assoc,h,← Category.assoc,hi,Category.assoc,sq,Category.assoc]

theorem relative_change {d d' e h : Odd X} (b : Good d e h) (b' : Good d' e h)
    {q : Even X X} [∀ k, IsIso (q k)] (eq : Chain d d' q)
    {i : Even K X} (w : Window d e h i) (v : Window d' e h i)
    (s : ∀ k ξ, q k ξ - ξ ∈ Set.range (i k)) :
    relative d' e h - relative d e h = alt (fun k => rlog (q k)) := by
  have p (k) : Pane (i k) (q k) := ⟨w.thin k,s k⟩
  choose u hu using fun k => (p k).lift
  have iso (k) := (p k).iso (hu k)
  rw [relative_eq b' v,relative_eq b w,
    trace_iso w.subexp (w.good b).clean (eq.restrict w.chain_d v.chain_d v.reflects hu),
    funext (fun k => rlog_eq (p k) (hu k))]
  abel

/-! ## Triangular systems -/

section
variable {C : Obj G P} (s : SumFrame (Elt A) (Elt B) (Elt C))

def glue (i : Elt M ⟶ Elt A) (j : Elt N ⟶ Elt B) := descProd (i ≫ s.inl) (j ≫ s.inr)

omit [P.Saturated] in
theorem glue_fst (ξ) : s.fst (glue s i j ξ) = i (fst ξ) := by
  simp [glue,← comp_app]

omit [P.Saturated] in
theorem glue_snd (ξ) : s.snd (glue s i j ξ) = j (snd ξ) := by
  simp [glue,← comp_app]

omit [P.Saturated] in
theorem glue_inl : inl ≫ glue s i j = i ≫ s.inl := by ext; simp [glue]

theorem glue_thin (em : Embeds (descProd s.inl s.inr)) (p : Thin i) (q : Thin j) : Thin (glue s i j) := by
  have e : glue s i j = mapProd i j ≫ descProd s.inl s.inr :=
    germ_ext (fun x => by simp [glue])
  rw [e]
  exact ⟨p.subexp.prod q.subexp,(p.embeds.prod q.embeds).comp em⟩

omit [P.Saturated] in
theorem range_glue {z} (x : s.fst z ∈ Set.range i) (y : s.snd z ∈ Set.range j) :
    z ∈ Set.range (glue s i j) := by
  obtain ⟨ξ,hx⟩ := x
  obtain ⟨η,hy⟩ := y
  exact ⟨pair ξ η,by simp [glue,hx,hy]; exact app_congr s.total z⟩

end

section
abbrev both (K L : Idx → Obj G P) (k) := (K k).prod (L k)

variable {Y Z : Idx → Obj G P}
variable {d e h : Odd X} {d' e' h' : Odd Y} {d'' e'' h'' : Odd Z}
variable (s : ∀ k, SumFrame (Elt (X k)) (Elt (Z k)) (Elt (Y k)))
variable {u : Even K X} {v : Even L Z}

omit [P.Saturated] in
theorem stable_glue (q₁ : Chain e' e (fun k => (s k).fst))
    (q₂ : Chain e' e'' (fun k => (s k).snd)) (m : Stable u e) (n : Stable v e'') :
    Stable (M := both K L) (fun k => glue (s k) (u k) (v k)) e' := by
  intro k ξ
  apply range_glue
  · rw [← q₁.app,glue_fst]; exact m ..
  · rw [← q₂.app,glue_snd]; exact n ..

theorem relative_triangle
    (em : ∀ k, Embeds (descProd (s k).inl (s k).inr))
    (b : Good d e h) (b' : Good d' e' h') (b'' : Good d'' e'' h'')
    (di : Chain d d' (fun k => (s k).inl)) (dq : Chain d' d'' (fun k => (s k).snd))
    (ei : Chain e e' (fun k => (s k).inl)) (eq : Chain e' e'' (fun k => (s k).snd))
    (ef : Chain e' e (fun k => (s k).fst))
    (hf : Chain h' h (fun k => (s k).fst)) (hq : Chain h' h'' (fun k => (s k).snd))
    (x : Window d e h u) (z : Window d'' e'' h'' v)
    (catch_fst : ∀ k ξ, (s k.bar).fst (d' k ξ - e' k ξ) ∈ Set.range (u k.bar))
    (catch_snd : ∀ k ξ, (s k.bar).snd (d' k ξ - e' k ξ) ∈ Set.range (v k.bar)) :
    relative d' e' h' = relative d e h + relative d'' e'' h'' := by
  let w : Even (both K L) Y := fun k => glue (s k) (u k) (v k)
  have y : Window d' e' h' w :=
    ⟨fun k => glue_thin _ (em k) (x.thin k) (z.thin k),stable_glue s ef eq x.stable_e z.stable_e,
      stable_glue s hf hq x.stable_h z.stable_h, fun k ξ =>
        range_glue _ (catch_fst k ξ) (catch_snd k ξ)⟩
  have l (k) : u k ≫ (s k).inl = inl ≫ w k := (glue_inl _).symm
  have r (k) : w k ≫ (s k).snd = snd ≫ v k := germ_ext (glue_snd _)
  rw [relative_eq b x,relative_eq b' y,relative_eq b'' z,
    trace_seq x.subexp y.subexp z.subexp (fun _ => seq_inl ..)
      (x.good b).clean (y.good b').clean
      (di.restrict x.chain_d y.chain_d y.reflects l)
      (dq.restrict y.chain_d z.chain_d z.reflects r),
    trace_seq x.subexp y.subexp z.subexp (fun _ => seq_inl ..)
      (x.good b).split.clean (y.good b').split.clean
      (ei.restrict x.chain_e y.chain_e y.reflects l)
      (eq.restrict y.chain_e z.chain_e z.reflects r)]
  abel
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
