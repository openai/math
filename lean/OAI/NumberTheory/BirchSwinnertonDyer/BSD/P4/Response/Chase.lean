module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Response

variable {C D : Type*} [Category* C] [Category* D]

/-- Wire, marker readings, shortenings; rigs on markers. -/
structure Glass (L : D ⥤ C) (I : Type*) [LE I] where
  wire : C
  mark : I → C
  rig : ∀ i, Rig L (mark i)
  read : ∀ i, wire ⟶ mark i
  clip : ∀ {i j}, i ≤ j → (mark j ⟶ mark i)
  read_clip : ∀ {i j} (h : i ≤ j), read j ≫ clip h = read i

attribute [reassoc] Glass.read_clip

variable {L : D ⥤ C} {I : Type*} [LE I]

/-- A seed on this wire, for durations short (s), middle (m), long (l). -/
def Glass.Seed (a : Glass L I) {s m : I} (sm : s ≤ m) (l : I) : Prop :=
  ∃ r : a.mark m ⟶ a.wire, a.read m ≫ r = 𝟙 _ ∧

    r ≫ a.read s = a.clip sm ∧
    (a.rig m).Lift (a.rig l) (r ≫ a.read l)

/-- Two widths with the same readings. -/
structure Octave (L : D ⥤ C) (I : Type*) [LE I] where
  lo : Glass L I
  hi : Glass L I
  rise : lo.wire ⟶ hi.wire
  gain : ∀ i, lo.mark i ≅ hi.mark i
  lifted : ∀ i, (lo.rig i).LIso (hi.rig i) (gain i)
  read_gain : ∀ i, lo.read i ≫ (gain i).hom = rise ≫ hi.read i
  clip_gain : ∀ {i j} (h : i ≤ j), lo.clip h ≫ (gain i).hom = (gain j).hom ≫ hi.clip h

attribute [reassoc] Octave.read_gain Octave.clip_gain

namespace Octave

/-- Arrow on wires, natural in width, with lifted readings at higher width. -/
structure Arrow (a b : Octave L I) (J : Set I) where
  lo : a.lo.wire ⟶ b.lo.wire
  hi : a.hi.wire ⟶ b.hi.wire
  natural : lo ≫ b.rise = a.rise ≫ hi
  reads : ∀ i ∈ J, ∃ g, (a.hi.rig i).Lift (b.hi.rig i) g ∧
    a.hi.read i ≫ g = hi ≫ b.hi.read i

variable {J : Set I} {a b d : Octave L I}

/-- High reading at low. -/
private def read (a : Octave L I) (i : I) : a.hi.wire ⟶ a.lo.mark i :=
  a.hi.read i ≫ (a.gain i).inv

@[reassoc]
private lemma rise_read (a : Octave L I) (i : I) : a.rise ≫ a.read i = a.lo.read i := by
  rw [read, ← read_gain_assoc, Iso.hom_inv_id, Category.comp_id]


@[reassoc]
private lemma read_clip (a : Octave L I) {i j} (h : i ≤ j) :
    a.read j ≫ a.lo.clip h = a.read i := by
  rw [read, read, ← cancel_mono (a.gain i).hom]
  simp only [Category.assoc, clip_gain, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, Glass.read_clip]

private lemma Arrow.reads_lo (f : Arrow a b J) {i} (h : i ∈ J) :
    ∃ g, (a.lo.rig i).Lift (b.lo.rig i) g ∧
      a.lo.read i ≫ g = f.lo ≫ b.lo.read i ∧
      a.read i ≫ g = f.hi ≫ b.read i := by
  obtain ⟨g,h,e⟩ := f.reads i h
  refine ⟨_, (a.lifted i).hom.comp (h.comp (b.lifted i).inv), ?_, ?_⟩
  · rw [read_gain_assoc, reassoc_of% e, ← Category.assoc a.rise, ← f.natural,
      Category.assoc, ← read, rise_read]
  · simp only [read, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% e]

/-- Tail square from a to d. -/
structure Tail (τ : a.lo.wire ⟶ d.lo.wire) (τ' : a.hi.wire ⟶ d.hi.wire) (s s' : I) where
  lo : a.lo.mark s ⟶ d.lo.mark s'
  hi : a.hi.mark s ⟶ d.hi.mark s'
  natural : lo ≫ (d.gain s').hom = (a.gain s).hom ≫ hi
  read_lo : a.lo.read s ≫ lo = τ ≫ d.lo.read s'
  read_hi : a.hi.read s ≫ hi = τ' ≫ d.hi.read s'
  split : (a.lo.rig s).LSM (d.lo.rig s') lo


variable {τ : a.lo.wire ⟶ d.lo.wire} {τ' : a.hi.wire ⟶ d.hi.wire} {s s' : I}

@[reassoc]
private lemma Tail.read_lo' (t : Tail τ τ' s s') :
    a.read s ≫ t.lo = τ' ≫ d.read s' := by
  rw [read, read, ← cancel_mono (d.gain s').hom]
  simp only [Category.assoc, t.natural, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, t.read_hi]

/-- Chase for the dual seed.

* `a` is the unary dual wire, `b` is on the edge.
* `τ` is window increase by π, so the short readings s are a tail in
  slightly longer s' readings at `d`, similarly l in l'.
* `p` is the duration of π.
* `f`, `g` are restriction and return; their composite is π.
-/
lemma seed [Abelian C] (f : Arrow a b J) (g : Arrow b d J)
    (composite : f.lo ≫ g.lo = τ) (composite' : f.hi ≫ g.hi = τ')
    (mono : Mono τ)
    {p m l l' : I} (sm : s ≤ m) (sm' : s' ≤ m) (ps : p ≤ s')
    (m_mem : m ∈ J) (s_mem : s' ∈ J) (l_mem : l' ∈ J)
    (S : Tail τ τ' s s') (T : Tail τ τ' l l')
    (kernel : ExactPair τ (d.lo.read p))
    (zero : S.lo ≫ d.lo.clip ps = 0)
    (epi : Epi (a.hi.read m))
    (seed : b.lo.Seed sm' l') :
    a.lo.Seed sm l := by
  -- Matrices at the high width work at the low width too.
  obtain ⟨fm,Lfm,rflm,hm⟩ := f.reads_lo m_mem
  obtain ⟨gs,_,rgls,hs⟩ := g.reads_lo s_mem

  obtain ⟨gl,Lgl,rgll,-⟩ := g.reads_lo l_mem
  obtain ⟨r,ret,prefix',L⟩ := seed
  -- The candidate, initially at the shifted width.
  let v := fm ≫ r ≫ g.lo
  have read_short : v ≫ d.lo.read s' = a.lo.clip sm ≫ S.lo := by
    -- Check on all inputs by precomposing with high reading.
    have : Epi (a.read m) := by unfold read; infer_instance
    rw [← cancel_epi (a.read m)]
    unfold v
    rw [Category.assoc fm, Category.assoc r, ← rgls, reassoc_of% prefix',
      reassoc_of% hm, read_clip_assoc, hs, reassoc_of% composite',
      read_clip_assoc, S.read_lo']
  have kill : v ≫ d.lo.read p = 0 := by
    rw [← d.lo.read_clip ps, reassoc_of% read_short, zero, comp_zero]
  -- Divide by π.
  refine ⟨kernel.lift v kill, ?_, ?_, ?_⟩
  · rw [← cancel_mono τ, Category.assoc, ExactPair.lift_f, Category.id_comp]
    unfold v
    rw [reassoc_of% rflm, reassoc_of% ret, composite]
  · have := S.split.split
    rw [← cancel_mono S.lo, Category.assoc, S.read_lo, ExactPair.lift_f_assoc, read_short]
  · apply T.split.lift_of_comp
    rw [Category.assoc, T.read_lo, ExactPair.lift_f_assoc]
    exact (Lfm.comp (L.comp Lgl)).congr (by simp only [v,Category.assoc,rgll])

end Octave

variable {C' D' : Type*} [Category* C'] [Category* D']

/-- Transfer of windows from one sensing to another (in particular via Echo). -/
structure Playback (L : D ⥤ C) (L' : D' ⥤ C') where
  F : C ⥤ C'
  rig {x} : Rig L x → Rig L' (F.obj x)
  lift {x y} {u : Rig L x} {v : Rig L y} {f} : u.Lift v f → (rig u).Lift (rig v) (F.map f)

variable {L' : D' ⥤ C'} (p : Playback L L')

def Glass.map (a : Glass L I) : Glass L' I where
  wire := p.F.obj a.wire
  mark i := p.F.obj (a.mark i)
  rig i := p.rig (a.rig i)
  read i := p.F.map (a.read i)
  clip e := p.F.map (a.clip e)
  read_clip e := by rw [← p.F.map_comp, Glass.read_clip]

lemma Glass.Seed.map {a : Glass L I} {s m l : I} {sm : s ≤ m}
    (h : a.Seed sm l) : (a.map p).Seed sm l := by
  obtain ⟨r,h₁,h₂,h₃⟩ := h
  exact ⟨p.F.map r,
    (p.F.map_comp ..).symm.trans ((congrArg _ h₁).trans (p.F.map_id _)),
    (p.F.map_comp ..).symm.trans (congrArg _ h₂),
    (p.lift h₃).congr (p.F.map_comp ..)⟩

lemma Playback.square {w x y z : C} {f : w ⟶ x} {g : x ⟶ z} {h : w ⟶ y} {i : y ⟶ z}
    (e : f ≫ g = h ≫ i) : p.F.map f ≫ p.F.map g = p.F.map h ≫ p.F.map i :=

  (p.F.map_comp ..).symm.trans ((congrArg _ e).trans (p.F.map_comp ..))

def Octave.map (a : Octave L I) : Octave L' I where
  lo := a.lo.map p
  hi := a.hi.map p
  rise := p.F.map a.rise
  gain i := p.F.mapIso (a.gain i)
  lifted i := ⟨p.lift (a.lifted i).hom,p.lift (a.lifted i).inv⟩
  read_gain i := p.square (a.read_gain i)
  clip_gain h := p.square (a.clip_gain h)

def Octave.Tail.map {a d : Octave L I} {τ : a.lo.wire ⟶ d.lo.wire} {τ' : a.hi.wire ⟶ d.hi.wire}
    {s s'} (t : Tail τ τ' s s') :
    Tail (a := a.map p) (d := d.map p) (p.F.map τ) (p.F.map τ') s s' where
  lo := p.F.map t.lo
  hi := p.F.map t.hi
  natural := p.square t.natural
  read_lo := p.square t.read_lo
  read_hi := p.square t.read_hi
  split :=
    let ⟨_,h,e⟩ := t.split.exists_ret
    ⟨p.lift t.split.lift, _, p.lift h,
      (p.F.map_comp ..).symm.trans ((congrArg _ e).trans (p.F.map_id _))⟩

end BSD.P4.Response

end OAI.NumberTheory.BirchSwinnertonDyer
