module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.RootDiagram
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Restriction

/-!
A diagram on root rings giving existence and uniqueness.
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

open scoped unitInterval
namespace Edge

variable {R W R' W' : Type} [CommRing R] [CommRing W] [CommRing R'] [CommRing W']
  {E : Edge R W} {F : Edge R' W'}

variable {a b c : E.RootDiagram}

section
variable [Nonempty (R →+* ℂ)]

def projects (e : ℕ+) (a b : E.RootDiagram) :
    Route (a.load e).u (b.load e).u → Route a.u b.u :=
  send _ (a.load_takes e).u (b.load_takes e).u

/-- Has a fitting lift at level e. -/
def Sound (e : ℕ+) (a b : E.RootDiagram) (p : Route a.x b.x) (q : Route a.u b.u) : Prop :=
  ∃ r, Fits (a.load e) (b.load e) p r ∧ projects e a b r = q

namespace Sound
variable (e : ℕ+)

lemma closed (a b : E.RootDiagram) : IsClosed {s : _ × _ | Sound e a b s.1 s.2} := by
  let g (s : Route a.x b.x × Route (a.load e).u (b.load e).u) := (s.1,projects e a b s.2)
  have hc : Continuous g := continuous_fst.prodMk
    ((continuous_send _ (a.load_takes e).u (b.load_takes e).u).comp continuous_snd)
  convert hc.isClosedMap _ (Fits.closed (a.load e) (b.load e)) using 1
  ext ⟨p,q⟩
  constructor
  · rintro ⟨r,h,rfl⟩
    exact ⟨(p,r),h,rfl⟩
  · rintro ⟨⟨p',r⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨r,h,rfl⟩

lemma exists_sound (a b : E.RootDiagram) (p : Route a.x b.x) : ∃ q, Sound e a b p q := by
  obtain ⟨r,hr⟩ := Fits.exists_fit (a.load e) (b.load e) p
  exact ⟨_,r,hr,rfl⟩

lemma sails (p : Path a.x b.x) (q : Path a.u b.u)
    (r : I → E.RootDiagram) (r0 : r 0 = a) (r1 : r 1 = b)
    (px : ∀ i, (r i).x = p i) (qu : ∀ i, (r i).u = q i)
    (fam : E.Family (fun i => (r i).ray)) :
    Sound e a b (sail p) (sail q) := by
  subst a b
  have f := RootDiagram.load_family e fam
  let s : Path ((r 0).load e).u ((r 1).load e).u := ⟨⟨_,u_cont _ f⟩,rfl,rfl⟩
  exact ⟨sail s,Fits.sails (a := (r 0).load e) (b := (r 1).load e)
    p s (fun i => (r i).load e) rfl rfl px (fun _ => rfl) f,
    send_sail _ ((r 0).load_takes e).u ((r 1).load_takes e).u s q
      (fun i => ((r i).load_takes e).u.trans (qu i))⟩

variable {e} {p : Route a.x b.x} {q : Route a.u b.u}

lemma fits (h : Sound e a b p q) : Fits a b p q := by
  obtain ⟨r,h,rfl⟩ := h
  rw [← send_id p]
  exact h.sends (a.load_takes e) (b.load_takes e)

lemma trans {r : Route b.x c.x} {s : Route b.u c.u}
    (h : Sound e a b p q) (k : Sound e b c r s) :
    Sound e a c (p.trans r) (q.trans s) := by
  obtain ⟨_,h,rfl⟩ := h
  obtain ⟨_,k,rfl⟩ := k
  exact ⟨_,h.trans k,send_trans ..⟩

lemma sends [Nonempty (R' →+* ℂ)] {f : E.Square F} {a' b' : F.RootDiagram} {d : ℕ+}
    (h : Sound e a b p q) (i : f.Takes a a') (j : f.Takes b b')
    (m : ℕ+) (k : (d:ℕ) * m = e * f.e) :
    Sound d a' b' (send _ i.x j.x p) (send _ i.u j.u q) := by
  obtain ⟨r,h,rfl⟩ := h
  refine ⟨_,h.sends (f.motor_takes e d m k i) (f.motor_takes e d m k j),?_⟩
  unfold projects
  rw [send_send,send_send]
  exact send_congr (f.motor_open e d m k) ..

lemma down (h : Sound e a b p q) {d : ℕ+} (k : d ∣ e) :
    Sound d a b p q := by
  let f : E.Square E := ⟨.id _,.id _,.id _,1,by decide,(pow_one _).symm,rfl,rfl⟩
  have r (c : E.RootDiagram) : f.Takes c c :=
    ⟨rfl,fun _ => rfl,fun _ _ => by simp [f]⟩
  obtain ⟨m,rfl⟩ := k
  rw [← send_id p,← send_id q]
  exact h.sends (r a) (r b) m (mul_one _).symm

end Sound

lemma sound_unique {p : Route a.x b.x} {q r : Route a.u b.u}
    (h : ∀ e, Sound e a b p q) (k : ∀ e, Sound e a b p r) :
    q = r := by
  have := E.conn
  apply route_ext
  intro G _ _ _ _
  let := E.loc.toAlgebra
  have := E.away
  obtain ⟨e,heal⟩ := heal_root (L := W) G E.clear
  have healed := heal (B := E.Deck e) (E.drop e).openMap (RingHom.congr_fun (E.drop e).onOpen)
  have := (E.hub e).conn
  have : ConnectedSpace (PrimeSpectrum (Root E.t e)) := (E.hub e).connected
  obtain ⟨_,hq,rfl⟩ := h e
  obtain ⟨_,hr,rfl⟩ := k e
  exact healed.report (a.load_takes e).u (b.load_takes e).u _ _
    (hq.eq.trans hr.eq.symm)

lemma sound_exists (a b : E.RootDiagram) (p : Route a.x b.x) : ∃ q, ∀ e, Sound e a b p q := by
  let S e := {q | Sound e a b p q}
  have cl e : IsClosed (S e) :=
    (Sound.closed e a b).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun e d => ⟨e*d,fun _ h => Sound.down h (dvd_mul_right ..),
      fun _ h => Sound.down h (dvd_mul_left ..)⟩)
    (fun e => Sound.exists_sound e a b p) (fun e => (cl e).isCompact) cl
  exact ⟨q,Set.mem_iInter.mp hq⟩

end

def dive (a b : E.RootDiagram) (p : Route a.x b.x) : Route a.u b.u :=
  have : Nonempty (R →+* ℂ) := ⟨a.x⟩
  (sound_exists a b p).choose

lemma dive_sound [Nonempty (R →+* ℂ)] (a b : E.RootDiagram) (p : Route a.x b.x) (e : ℕ+) :
    Sound e a b p (dive a b p) :=
  (sound_exists a b p).choose_spec e

lemma dive_eq [Nonempty (R →+* ℂ)] (a b : E.RootDiagram) (p : Route a.x b.x) (q : Route a.u b.u) :
    dive a b p = q ↔ ∀ e, Sound e a b p q :=
  ⟨fun h => h ▸ dive_sound a b p,sound_unique (dive_sound a b p)⟩

-- Copied continuous_of_graph from PeriodRelations.Oar.CutsSnap for imports
private lemma continuous_of_graph {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [CompactSpace F]
    {f : E → F} (h : IsClosed {z : E × F | f z.1 = z.2}) : Continuous f :=
  continuous_iff_isClosed.mpr fun A hA => by
    rw [show f ⁻¹' A = Prod.fst '' ({z : E × F | f z.1 = z.2} ∩ Prod.snd ⁻¹' A)
      by ext; simp]
    exact isClosedMap_fst_of_compactSpace _ (h.inter (hA.preimage continuous_snd))

lemma dive_cont (a b : E.RootDiagram) : Continuous (dive a b) := by
  have : Nonempty (R →+* ℂ) := ⟨a.x⟩
  apply continuous_of_graph
  simp only [dive_eq, Set.ofPred_forall]
  exact isClosed_iInter fun e => Sound.closed e a b

lemma dive_trans (a b c : E.RootDiagram) (p : Route a.x b.x) (q : Route b.x c.x) :
    dive a c (p.trans q) = (dive a b p).trans (dive b c q) :=
  have : Nonempty (R →+* ℂ) := ⟨a.x⟩
  (dive_eq ..).mpr fun e => (dive_sound _ b p e).trans (dive_sound _ _ q e)

lemma dive_natural {f : E.Square F} {a' b' : F.RootDiagram}
    (i : f.Takes a a') (j : f.Takes b b') (p : Route a.x b.x) :
    send _ i.u j.u (dive a b p) = dive a' b' (send _ i.x j.x p) := by
  have : Nonempty (R →+* ℂ) := ⟨a.x⟩
  have : Nonempty (R' →+* ℂ) := ⟨a'.x⟩
  exact ((dive_eq ..).mpr fun e => (dive_sound _ _ p e).sends i j ⟨f.e,f.pos⟩ rfl).symm

def Runs.pack {ray x u} (h : E.Runs ray x u) : E.RootDiagram := ⟨_,_,_,h⟩

def flow (E : Edge R W) : E.Flow where
  up h k := dive h.pack k.pack
  cont h k := dive_cont h.pack k.pack
  trans h k l := dive_trans h.pack k.pack l.pack
  sails h k p q _ h0 h1 runs fam :=
    have : Nonempty (R →+* ℂ) := ⟨p 0⟩
    (dive_eq h.pack k.pack ..).mpr fun e =>
      Sound.sails (a := h.pack) (b := k.pack) e p q (fun i => (runs i).pack)
        (RootDiagram.ext p.source q.source h0) (RootDiagram.ext p.target q.target h1)
        (fun _ => rfl) (fun _ => rfl) fam
  loc h k p :=
    have : Nonempty (R →+* ℂ) := ⟨h.pack.x⟩
    (dive_sound h.pack k.pack p 1).fits.eq

theorem current : Current :=
  ⟨⟨{ flow := flow
      natural := fun f => fun h k h' k' i j _ _ ha hb p =>
        dive_natural (a := h.pack) (b := k.pack) (a' := h'.pack) (b' := k'.pack)
          (f := f) ⟨i,ha⟩ ⟨j,hb⟩ p }⟩⟩

/-- Characterization. -/
lemma up_sound [Current] [Nonempty (R →+* ℂ)]
    (a b : E.RootDiagram) (p : Route a.x b.x) (e : ℕ+) :
    Sound e a b p (E.up a.runs b.runs p) := by
  refine ⟨(E.hub e).up (a.load e).runs (b.load e).runs p, ?_, ?_⟩
  · erw [Fits,loc_up, RootDiagram.leg,RootDiagram.leg,trans_symm_cancel]
  · exact ((E.drop e).send_up (a.load e).runs (b.load e).runs a.runs b.runs
      rfl rfl (a.load_takes e).u (b.load_takes e).u
      (a.load_takes e).sends (b.load_takes e).sends p).trans
      (congrArg _ (send_id p))

end Edge
end OAI.AlgebraicGeometry.ZilberPink.Tangent
