module

public import OAI.Geometry.PlaneColoring.Sea.Five

/-!
The five-color theorem rules out a sea label in the cochain formulation.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Sea

structure Six (V : Type*) where
  pos : V → ℂ
  lab : V → Fin 6
  edge : V → V → Prop
  symm : ∀ {u v}, edge u v → edge v u
  diff : ∀ {u v}, edge u v → lab u ≠ lab v
  near : V → V → Prop
  refl : ∀ u, near u u
  flip : ∀ {u v}, near u v → near v u
  short : ∀ {u v}, edge u v ∨ near u v → dist (pos u) (pos v) ≤ 10

namespace Six
variable {V : Type*} (G : Six V)

def Has (u : V) (b : Fin 6) : Prop := ∃ v, G.edge u v ∧ G.lab v = b

def Prof (u : V) (b : Fin 6) : Set V :=
  {v | G.lab v = G.lab u ∧ G.Has v b ∧ G.near v u}

/-- For every sea label a, group the edges from a to another
label b according to comparisons against the other endpoints of
such edges (on the a side). -/
@[ext] structure Port where
  a : Fin 6
  b : Fin 6
  prof : Set V
  valid : ∃ u, G.lab u = a ∧ G.Has u b ∧ G.Prof u b = prof

def At (u : V) (x : G.Port) : Prop :=
  G.lab u = x.a ∧ G.Has u x.b ∧ G.Prof u x.b = x.prof

def rep (x : G.Port) := x.valid.choose

lemma at_rep (x : G.Port) : G.At (G.rep x) x := x.valid.choose_spec

lemma port_diff (x : G.Port) : x.a ≠ x.b := by
  obtain ⟨u,h,⟨v,e,l⟩,_⟩ := x.valid
  rw [← h, ← l]
  exact G.diff e

variable {x y : G.Port} {u v : V}

/-- Switching representatives preserves comparisons. -/
lemma switch (h : G.At u x) (k : G.At v y)
    (a : x.a = y.a) (b : x.b = y.b) :
    G.near u v ↔ G.near u (G.rep y) := by
  have hv := G.at_rep y
  have aux {w} (l : G.At w y) : G.near u w ↔ u ∈ y.prof := by
    rw [← l.2.2]
    constructor
    · exact fun e => ⟨h.1.trans (a.trans l.1.symm), b ▸ h.2.1, e⟩
    · exact fun e => e.2.2
  exact (aux k).trans (aux hv).symm

lemma close (h : G.At u x) :
    dist (G.pos u) (G.pos (G.rep x)) ≤ 10 :=
  G.short (.inr ((G.switch h h rfl rfl).mp (G.refl u)))

def encode (a b : Fin 6) : Fin 5 :=
  ⟨if b < a then b.val else b.val - 1, by split <;> omega⟩

lemma decode : ∀ a b c, a ≠ b → a ≠ c → encode a b = encode a c → b = c := by decide

def tag (x : G.Port) := encode x.a x.b

open Classical

def bit (x y : G.Port) : F₂ :=
  if x.a = y.a ∧ G.tag x = G.tag y ∧ G.near (G.rep x) (G.rep y) then 1 else 0

lemma eval_bit (h : G.At u x) (k : G.At v y) (l : G.tag x = G.tag y) :
    G.bit x y = if G.lab u = G.lab v ∧ G.near u v then 1 else 0 := by
  by_cases a : x.a = y.a
  · have b : x.b = y.b :=
      decode x.a _ _ (G.port_diff _) (a ▸ G.port_diff _) (l.trans (by rw [tag, a]))
    have n : G.near u v ↔ G.near (G.rep x) (G.rep y) := by
      rw [G.switch h k a b]
      exact (Iff.intro G.flip G.flip).trans
        ((G.switch (G.at_rep y) h a.symm b.symm).trans (Iff.intro G.flip G.flip))
    have m := h.1.trans (a.trans k.1.symm)
    simp only [bit, a, l, n, m, true_and]
  · have m : G.lab u ≠ G.lab v := by rw [h.1,k.1]; exact a
    simp [bit, a, m]

/-- Five-graph all at once for all sea labels. Different sea labels
are disconnected and compare by 0. -/
def ports : Five G.Port where
  pos x := G.pos (G.rep x)
  label := G.tag
  link x y := ∃ u, G.At u x ∧ G.At u y
  refl x := ⟨_, G.at_rep _, G.at_rep _⟩
  symm := by rintro x y ⟨u,h⟩; exact ⟨u,h.symm⟩
  short := by
    rintro x y ⟨u,h,k⟩
    apply le_trans (dist_triangle _ (G.pos u) _)
    rw [dist_comm _ (G.pos u)]
    exact (add_le_add (G.close h) (G.close k)).trans (by norm_num)
  β := G.bit
  diag x := by simp [bit, G.refl]
  flip x y := by
    unfold bit
    simp only [eq_comm (a := x.a) (b := y.a), eq_comm (a := G.tag x) (b := G.tag y),
      show G.near (G.rep x) (G.rep y) ↔ G.near (G.rep y) (G.rep x) from ⟨G.flip,G.flip⟩]
  local_bit := by
    intro x y h
    unfold bit at h
    split at h
    · rename_i k
      exact ⟨k.2.1, (G.short (.inr k.2.2)).trans (by norm_num)⟩
    · contradiction
  rule := by
    rintro x y x' y' ⟨u,h,k⟩ ⟨v,h',k'⟩ lx ly
    exact (G.eval_bit h h' lx).trans (G.eval_bit k k' ly).symm

structure Patch where
  pal : Finset (Fin 6)
  card : pal.card = 3
  hit : V → Prop
  lab_mem : ∀ u, hit u → G.lab u ∈ pal
  agree : ∀ u v, hit u → hit v → G.lab u = G.lab v →
    ∀ b ∈ pal, G.Has u b → G.Has v b → G.Prof u b = G.Prof v b

/-- Corrected through-edge cost agrees with W far away,
and on any patch splits into endpoint and label costs. -/
def IsCorrection (c : V → V → F₂) :=
  (∀ u v, c u v = c v u) ∧
  (∀ u v, G.edge u v → 6000 < ‖G.pos u‖ → c u v = W (G.pos u) (G.pos v)) ∧
  ∀ P : G.Patch, ∃ (g : V → F₂) (k : Fin 6 → Fin 6 → F₂),
    (∀ a b, k a b = k b a) ∧
    ∀ u v, P.hit u → P.hit v → G.edge u v →
      c u v = g u + g v + k (G.lab u) (G.lab v)

def mkPort (u : V) (b : Fin 6) (h : G.Has u b) : G.Port :=
  ⟨_, _, _, u, rfl, h, rfl⟩

section
variable [Inhabited G.Port]

def port (u : V) (b : Fin 6) : G.Port :=
  if h : G.Has u b then G.mkPort u b h else default

lemma at_port {b} (h : G.Has u b) : G.At u (G.port u b) := by
  rw [port, dite_eq_left h]
  exact ⟨rfl,h,rfl⟩

lemma port_eq (P : G.Patch) (hu : P.hit u) (hv : P.hit v) (l : G.lab u = G.lab v)
    {b} (hb : b ∈ P.pal) (eu : G.Has u b) (ev : G.Has v b) :
    G.port u b = G.port v b := by
  rw [port, dite_eq_left eu, port, dite_eq_left ev]
  exact Port.ext l rfl (P.agree _ _ hu hv l _ hb eu ev)

private theorem uniqueVal {I Y : Type*} [Inhabited Y] (p : I → Prop) (f : I → Y)
    (h : ∀ i j, p i → p j → f i = f j) : ∃ y, ∀ i, p i → f i = y := by
  by_cases hp : ∃ i, p i
  · exact ⟨f hp.choose, fun i hi => h i _ hi hp.choose_spec⟩
  · exact ⟨default, fun i hi => (hp ⟨i,hi⟩).elim⟩

private theorem offset
    {s : Finset (Fin 6)} (hc : s.card ≤ 2) (w : Fin 6 → Fin 6 → F₂)
    (diag : ∀ b, w b b = 0) (sym : ∀ b c, w b c = w c b) :
    ∃ f : Fin 6 → F₂, ∀ b ∈ s, ∀ c ∈ s, w b c = f b + f c := by
  rcases s.eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact ⟨0, by simp [e]⟩
  refine ⟨w x, fun b hb c hc' => ?_⟩
  by_cases e : b = c
  · simp [e, diag, CharTwo.add_self_eq_zero]
  have hs : ({b,c} : Finset _) = s := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc')
    · simpa [e] using hc
  rw [← hs, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · rw [diag, zero_add]
  · rw [diag, add_zero, sym]

/-- Local integration of half-edge costs on a patch. All incident
ports at one tile form a clique. Within the patch the ports we use
depend only on label pair, and at most two ports occur per sea label. -/
private theorem integrate (P : G.Patch) (f : G.Port → G.Port → F₂)
    (diag : ∀ x, f x x = 0) (sym : ∀ x y, f x y = f y x)
    (half : V → Fin 6 → F₂)
    (change_port : ∀ u b c, G.Has u b → G.Has u c →
      half u b + half u c = f (G.port u b) (G.port u c)) :
    ∃ (g : V → F₂) (m : Fin 6 → Fin 6 → F₂)
      (ports : Fin 6 → Fin 6 → G.Port),
      ∀ u v, P.hit u → P.hit v → G.edge u v →
        G.port u (G.lab v) = ports (G.lab u) (G.lab v) ∧
        half u (G.lab v) = g u + m (G.lab u) (G.lab v) := by
  have (a b : Fin 6) : ∃ x, ∀ u,
      (P.hit u ∧ G.lab u = a ∧ b ∈ P.pal ∧ G.Has u b) → G.port u b = x := by
    apply uniqueVal
    rintro u v ⟨hu,rfl,hb,eu⟩ ⟨hv,l,_,ev⟩
    exact G.port_eq P hu hv l.symm hb eu ev
  choose ports hp using this
  have (a : Fin 6) : ∃ m : Fin 6 → F₂, a ∈ P.pal →
      ∀ b ∈ P.pal.erase a, ∀ c ∈ P.pal.erase a,
        f (ports a b) (ports a c) = m b + m c := by
    by_cases ha : a ∈ P.pal
    · have hc : (P.pal.erase a).card ≤ 2 := by
        rw [Finset.card_erase_of_mem ha, P.card]
      obtain ⟨m,hm⟩ := offset hc (fun b c => f (ports a b) (ports a c))
        (fun _ => diag _) (fun _ _ => sym _ _)
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun h => (ha h).elim⟩
  choose m hm using this
  have (u : V) : ∃ g, ∀ v, (P.hit u ∧ P.hit v ∧ G.edge u v) →
      half u (G.lab v) + m (G.lab u) (G.lab v) = g := by
    apply uniqueVal
    rintro v w ⟨hu,hv,e⟩ ⟨_,hw,l⟩
    have ev : G.Has u (G.lab v) := ⟨_,e,rfl⟩
    have ew : G.Has u (G.lab w) := ⟨_,l,rfl⟩
    have pv := P.lab_mem _ hv
    have pw := P.lab_mem _ hw
    have h := change_port _ _ _ ev ew
    rw [hp _ _ _ ⟨hu,rfl,pv,ev⟩, hp _ _ _ ⟨hu,rfl,pw,ew⟩,
      hm _ (P.lab_mem _ hu) _ (Finset.mem_erase.mpr ⟨(G.diff e).symm,pv⟩)
        _ (Finset.mem_erase.mpr ⟨(G.diff l).symm,pw⟩)] at h
    grind only
  choose g hg using this
  exact ⟨g,m,ports, fun u v hu hv e =>
    ⟨hp _ _ _ ⟨hu,rfl,P.lab_mem _ hv,_,e,rfl⟩,
      CharTwo.add_eq_iff_eq_add.mp (hg _ _ ⟨hu,hv,e⟩)⟩⟩

private theorem build : ∃ c, G.IsCorrection c := by
  obtain ⟨f,diag,sym,tri,far⟩ := G.ports.correction
  have (u : V) : ∃ x, ∀ b, G.Has u b → G.At u x := by
    by_cases h : ∃ b, G.Has u b
    · exact ⟨_, fun _ _ => G.at_port h.choose_spec⟩
    · exact ⟨default, fun b hb => (h ⟨b,hb⟩).elim⟩
  choose base hb using this
  let p (x : G.Port) := G.pos (G.rep x)
  let half u b := W (G.pos u) (p (base u)) + f (base u) (G.port u b)
  have change_port u b c (e : G.Has u b) (l : G.Has u c) :
      half u b + half u c = f (G.port u b) (G.port u c) := by
    have t := tri (base u) (G.port u b) (G.port u c)
      ⟨_, hb _ _ e, G.at_port e⟩ ⟨_, G.at_port e, G.at_port l⟩ ⟨_, hb _ _ e, G.at_port l⟩
    unfold half
    grind only
  have eval (u b) (e : G.Has u b) (hu : 5500 < ‖G.pos u‖) :
      half u b = W (G.pos u) (p (G.port u b)) := by
    have d : dist (G.pos u) (p (base u)) ≤ 10 := G.close (hb _ _ e)
    have h' : 5000 < ‖p (base u)‖ := by
      linarith only [hu,d,norm_sub_norm_le (G.pos u) (p (base u)),
        dist_eq_norm (G.pos u) (p (base u))]
    have wf : f (base u) (G.port u b) = W (p (base u)) (p (G.port u b)) :=
      far _ _ ⟨u, hb _ _ e, G.at_port e⟩ h'
    have d' : dist (G.pos u) (p (G.port u b)) ≤ 10 := G.close (G.at_port e)
    rw [W_far 10 (by linarith only [hu]) d d'] at wf
    unfold half
    rw [wf, CharTwo.add_cancel_left]
  let c u v := half u (G.lab v) + half v (G.lab u) +
    W (p (G.port u (G.lab v))) (p (G.port v (G.lab u)))
  refine ⟨c, fun u v => ?_, fun u v e hu => ?_, fun P => ?_⟩
  · unfold c
    rw [add_comm (half u _), W_symm]
  · have eu : G.Has u (G.lab v) := ⟨_,e,rfl⟩
    have ev : G.Has v (G.lab u) := ⟨_,G.symm e,rfl⟩
    have d := G.short (.inl e)
    have hv : 5500 < ‖G.pos v‖ := by
      linarith only [hu,d,norm_sub_norm_le (G.pos u) (G.pos v), dist_eq_norm (G.pos u) (G.pos v)]
    have d₁ : dist (G.pos u) (p (G.port u (G.lab v))) ≤ 20 :=
      (G.close (G.at_port eu)).trans (by norm_num)
    have d₂ : dist (G.pos u) (p (G.port v (G.lab u))) ≤ 20 :=
      (dist_triangle _ _ _).trans ((add_le_add d (G.close (G.at_port ev))).trans (by norm_num))
    have h : 2 * 20 < ‖G.pos u‖ := by linarith only [hu]
    unfold c
    rw [eval _ _ eu (by linarith only [hu]), eval _ _ ev hv,
      W_far _ h d₁ d₂, W_far _ h (d.trans (by norm_num)) d₂]
    grind only
  · obtain ⟨g,m,ports,split⟩ := G.integrate P f diag sym half change_port
    let k a b := m a b + m b a + W (p (ports a b)) (p (ports b a))
    refine ⟨g,k, fun a b => ?_, fun u v hu hv e => ?_⟩
    · unfold k
      rw [add_comm (m a b), W_symm]
    · obtain ⟨port1,h1⟩ := split _ _ hu hv e
      obtain ⟨port2,h2⟩ := split _ _ hv hu (G.symm e)
      unfold c k
      rw [port1,port2,h1,h2]
      ac_rfl

end

theorem correction : ∃ c, G.IsCorrection c := by
  by_cases h : ∃ u v, G.edge u v
  · obtain ⟨u,v,e⟩ := h
    let : Inhabited G.Port := ⟨G.mkPort u (G.lab v) ⟨v,e,rfl⟩⟩
    exact G.build
  · exact ⟨fun _ _ => 0, fun _ _ => rfl, fun u v e => (h ⟨u,v,e⟩).elim,
      fun _ => ⟨0, 0, fun _ _ => rfl, fun u v _ _ e => (h ⟨u,v,e⟩).elim⟩⟩
