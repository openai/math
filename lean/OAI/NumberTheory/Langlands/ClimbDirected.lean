module
public import OAI.NumberTheory.Langlands.AbelClimb
public import OAI.NumberTheory.Langlands.MorMetric

/-!
# Directed extension of Climb

A cofinal sequence need not exist. Choose a sequence capturing
all length. Extend its limiting object to a cocone over the whole
system by closing relations into graphs.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac RankMetric
open bip Filter Topology

variable {C : Ac} [Abel C] [Measured C] {A B : C}

public theorem Sb.isGraph_of_rk {R : Sb (bip A B)}
    (hr : rk R ≤ len C A) (hd : fst.push R = ⊤) : R.IsGraph := by
  refine (Sb.isGraph_iff R).mpr ⟨hd,(len_faithful C).sb_eq_zero.mp ?_⟩
  rw [Sb.rk_eq, ← (len C).sb_push_add fst, hd, Length.sb_top] at hr
  exact le_antisymm (nonpos_of_add_le_right hr) ((len C).sb_nonneg _)

namespace Climb

variable {I : Type*} [Preorder I] [IsDirectedOrder I]

structure Sys (I : Type*) [Preorder I] (C : Ac) [Abel C] [Measured C] where
  r : ℝ
  X : I → C
  small : ∀ i, len C (X i) ≤ r
  f : ∀ ⦃i j⦄, i ≤ j → Mor (X i) (X j)
  id : ∀ i, f (le_refl i) = aid (X i)
  seq {i j k} (hij : i ≤ j) (hjk : j ≤ k) : f hij ≫ₐ f hjk = f (hij.trans hjk)
  rich : ∀ ε > 0, ∃ i, ∀ j (h : i ≤ j), r - ε ≤ (len C).rk (f h)

structure Capture (s : Sys I C) where
  a : ℕ → I
  mono : Monotone a
  rich : ∀ ε > 0, ∃ n, ∀ j (h : a n ≤ j), s.r - ε ≤ (len C).rk (s.f h)
  Y : C
  g : ∀ n, Mor (s.X (a n)) Y
  lenY : len C Y = s.r
  compat : ∀ n m (h : n ≤ m), s.f (mono h) ≫ₐ g m = g n
  dense : ∀ ε > 0, ∃ n, s.r - ε ≤ (len C).rk (g n)

theorem exists_capture (s : Sys I C) {P : C → Prop} (hc : Climb (len C) P)
    (h : ∀ i, P (s.X i)) : Nonempty (Capture s) := by
  obtain ⟨u,-,hu,hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose b hb using fun n => s.rich _ (hu n)
  let a : ℕ → I := Nat.rec (b 0) fun n i => (exists_ge_ge i (b (n+1))).choose
  have hba (n) : b n ≤ a n := by
    cases n with
    | zero => exact le_refl _
    | succ n => exact (exists_ge_ge (a n) (b (n+1))).choose_spec.2
  have ma : Monotone a := monotone_nat_of_le_succ fun n =>
    (exists_ge_ge (a n) (b (n+1))).choose_spec.1
  have hr : ∀ ε > 0, ∃ n, ∀ m ≥ n, ∀ j (h' : a m ≤ j), s.r - ε ≤ (len C).rk (s.f h') := by
    intro ε he
    obtain ⟨n,hn⟩ := (hu'.eventually (gt_mem_nhds he)).exists
    refine ⟨n, fun m hm j h' => ?_⟩
    have h'' := (hba n).trans (ma hm)
    refine ((sub_le_sub_left hn.le _).trans (hb n j (h''.trans h'))).trans ?_
    rw [← s.seq h'' h']
    exact (len C).rk_seq_le_right ..
  obtain ⟨Y,g,hy,hg,d⟩ := hc s.r (fun n => s.X (a n)) (fun _ => h _) (fun _ => s.small _)
    (fun _ _ e => s.f (ma e)) (fun _ => s.id _) (fun _ _ _ _ _ => s.seq _ _)
    (fun ε he => (hr ε he).imp fun _ H m hm _ e => H m hm _ (ma e))
  exact ⟨a, ma, fun ε he => (hr ε he).imp fun _ H => H _ le_rfl, Y, g, hy, hg, d⟩

namespace Capture

variable {s : Sys I C} (t : Capture s)

abbrev Idx (i : I) := {p : ℕ × I // i ≤ p.2 ∧ t.a p.1 ≤ p.2}

theorem dir (i : I) : IsDirectedOrder (t.Idx i) := by
  constructor
  rintro ⟨⟨n,j⟩,hj,-⟩ ⟨⟨m,k⟩,_,_⟩
  obtain ⟨l,hjl,hkl⟩ := exists_ge_ge j k
  obtain ⟨l',hl,ha⟩ := exists_ge_ge l (t.a (max n m))
  exact ⟨⟨⟨max n m,l'⟩, hj.trans (hjl.trans hl), ha⟩,
    ⟨le_max_left _ _,hjl.trans hl⟩, ⟨le_max_right _ _,hkl.trans hl⟩⟩

def diff (i : I) (p : t.Idx i) : Mor (bip (s.X i) (s.X (t.a p.val.1))) (s.X p.val.2) :=
  snd ≫ₐ s.f p.prop.2 - fst ≫ₐ s.f p.prop.1

def rel (i : I) (p : t.Idx i) : Sb (bip (s.X i) t.Y) :=
  (bip.map (aid (s.X i)) (t.g p.val.1)).push (t.diff i p).ker

omit [IsDirectedOrder I] in
theorem pair_mem (i : I) (p : t.Idx i) (x y) :
    pair x y ∈ t.rel i p ↔ ∃ z, s.f p.prop.2 z = s.f p.prop.1 x ∧ t.g p.val.1 z = y := by
  constructor
  · rintro ⟨v,hv,e⟩
    simp only [map_apply, Mor.aid_apply, pair_inj] at e
    rcases e with ⟨rfl,rfl⟩
    refine ⟨_, ?_,rfl⟩
    simpa [diff, sub_eq_zero] using hv
  · rintro ⟨z,hz,rfl⟩
    exact ⟨pair x z, by simp [diff,hz]⟩

omit [IsDirectedOrder I] in
theorem rel_mono (i : I) : Monotone (t.rel i) := by
  rintro p q ⟨hn,hj⟩ w hw
  rw [← pair_eta w, t.pair_mem] at hw ⊢
  obtain ⟨z,e,d⟩ := hw
  refine ⟨s.f (t.mono hn) z, ?_, ?_⟩
  · rw [← Mor.seq_apply, s.seq, ← s.seq p.prop.2 hj,
      Mor.seq_apply, e, ← Mor.seq_apply, s.seq]
  · rw [← Mor.seq_apply, t.compat _ _ hn, d]

variable [LengthComplete C]

def R (i : I) : Sb (bip (s.X i) t.Y) := ⨆ p, t.rel i p

theorem len_R (i : I) : rk (t.R i) ≤ len C (s.X i) := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n,hn⟩ := t.rich ε he
  obtain ⟨j,hj,ha⟩ := exists_ge_ge i (t.a n)
  let p : t.Idx i := ⟨(n,j),hj,ha⟩
  let : Nonempty (t.Idx i) := ⟨p⟩
  let := t.dir i
  refine le_of_tendsto ((continuous_rk.tendsto _).comp (tendsto_atTop_iSup (t.rel_mono i))) ?_
  filter_upwards [eventually_ge_atTop p] with q hq
  have hp := t.mono (show n ≤ _ from hq.1)
  have hd : s.r - ε ≤ (len C).rk (t.diff i q) := by
    refine (hn _ (hp.trans q.prop.2)).trans ((len C).rk_le_of_range_le ?_)
    rintro _ ⟨x,rfl⟩
    exact ⟨pair 0 (s.f hp x), by simp [diff, ← s.seq hp q.prop.2]⟩
  change rk (t.rel i q) ≤ _
  rw [rel, Sb.rk_eq]
  refine ((len C).sb_push_le ..).trans ?_
  have h := (len C).ker_add_rk (t.diff i q)
  rw [Length.bip] at h
  linarith [s.small (t.a q.val.1)]

theorem dom_R (i : I) : fst.push (t.R i) = ⊤ := by
  refine top_unique (gap_nonpos.mp (le_of_forall_pos_le_add fun ε he => ?_))
  obtain ⟨n,hn⟩ := t.rich ε he
  obtain ⟨j,hj,ha⟩ := exists_ge_ge i (t.a n)
  have h : (s.f hj).pull (s.f ha).range ≤ fst.push (t.R i) := by
    rintro x ⟨z,hz⟩
    refine ⟨pair x (t.g n z), ?_, by simp⟩
    apply le_iSup (t.rel i) ⟨(n,j),hj,ha⟩
    exact (t.pair_mem ..).mpr ⟨z,hz,rfl⟩
  refine (gap_anti_right h _).trans ?_
  rw [← Mor.gap_gc]
  refine (gap_mono_left le_top _).trans ?_
  rw [gap_eq, top_sup_eq, Sb.rk_top, Sb.rk_eq, ← Length.rk]
  linarith [hn j ha, s.small j]

theorem compat_R {i k : I} (h : i ≤ k) :
    t.R i ≤ (bip.map (s.f h) (aid t.Y)).pull (t.R k) := by
  refine iSup_le fun p w hw => ?_
  obtain ⟨j,hj,hj'⟩ := exists_ge_ge k p.val.2
  rw [Mor.mem_pull, map_apply, Mor.aid_apply]
  rw [← pair_eta w, t.pair_mem] at hw
  obtain ⟨z,e,d⟩ := hw
  apply le_iSup (t.rel k) ⟨(p.val.1,j),hj,p.prop.2.trans hj'⟩
  refine (t.pair_mem ..).mpr ⟨z,?_,d⟩
  change s.f (p.prop.2.trans hj') z = s.f hj (s.f h _)
  rw [← s.seq p.prop.2 hj', Mor.seq_apply, e,
    ← Mor.seq_apply, s.seq, ← Mor.seq_apply (s.f h) (s.f hj), s.seq h hj]

theorem extend :
    ∃ g : ∀ i, Mor (s.X i) t.Y, (∀ i j h, s.f h ≫ₐ g j = g i) ∧
      ∀ ε > 0, ∃ i, s.r - ε ≤ (len C).rk (g i) := by
  choose g hg using fun i => (Sb.isGraph_of_rk (t.len_R i) (t.dom_R i)).exists_graph
  refine ⟨g, fun i j h => Mor.ext fun x => ?_, fun ε he => ?_⟩
  · have : pair x (g i x) ∈ t.R i := by rw [← hg]; simp
    simpa [← hg] using t.compat_R h this
  · obtain ⟨n,hn⟩ := t.dense ε he
    have h : g (t.a n) = t.g n := by
      refine Mor.ext fun x => ?_
      have : pair x (t.g n x) ∈ t.R (t.a n) := by
        apply le_iSup (t.rel _) ⟨(n,t.a n),le_rfl,le_rfl⟩
        exact (t.pair_mem ..).mpr ⟨x,rfl,rfl⟩
      simpa [← hg] using this
    exact ⟨t.a n, h.symm ▸ hn⟩

end Capture

public theorem directed [LengthComplete C] {P : C → Prop} (hc : Climb (len C) P)
    (r : ℝ) (X : I → C) (hp : ∀ i, P (X i)) (hX : ∀ i, len C (X i) ≤ r)
    (f : ∀ ⦃i j⦄, i ≤ j → Mor (X i) (X j))
    (hid : ∀ i, f (le_refl i) = aid (X i))
    (hs : ∀ i j k (h : i ≤ j) (h' : j ≤ k), f h ≫ₐ f h' = f (h.trans h'))
    (hr : ∀ ε > 0, ∃ i, ∀ j (h : i ≤ j), r - ε ≤ (len C).rk (f h)) :
    ∃ (Y : C) (g : ∀ i, Mor (X i) Y), len C Y = r ∧
      (∀ i j (h : i ≤ j), f h ≫ₐ g j = g i) ∧
      ∀ ε > 0, ∃ i, r - ε ≤ (len C).rk (g i) := by
  let s : Sys I C := ⟨r,X,hX,f,hid,hs _ _ _,hr⟩
  obtain ⟨t⟩ := exists_capture s hc hp
  obtain ⟨g,h⟩ := t.extend
  exact ⟨t.Y, g, t.lenY, h⟩

end Climb
end OAI.NumberTheory.Langlands
